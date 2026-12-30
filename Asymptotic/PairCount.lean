module
public import Asymptotic.Sparse
public import Asymptotic.Exposure
public import Asymptotic.Slots
public import Asymptotic.Marks

@[expose] public section
noncomputable section
namespace ErdosAsymptotic.Grid
open Finset Distance Prefix Late

variable {β ι γ κ : Type*} [Fintype κ]

/-- Two specified slots support tails with distinct traces.
The first predicate is read from the first trace. -/
def pairEvent (J : Finset ι) (L : ι → β) (F : ι → γ) (P : γ → Prop)
    (x y : β) : Prop :=
  ∃ i ∈ J, ∃ a ∈ J, x = L i ∧ y = L a ∧ P (F i) ∧ F i ≠ F a

theorem count_slots (J : Finset ι) (L : ι → β) (F : ι → γ) (P : γ → Prop)
    (x y : κ → β) (k : ℝ) (hk : 2 ≤ k)
    (one : ∀ a, E (fun σ => bit (x σ = a)) = 1/k ∧
      E (fun σ => bit (y σ = a)) = 1/k)
    (two : ∀ a b, E (fun σ => bit (x σ = a ∧ y σ = b)) ≤ 1/(k*(k-1))) :
    k * (k + J.card) * E (fun σ => bit (pairEvent J L F P (x σ) (y σ))) ≤
      4 * ∑ i ∈ J, ∑ a ∈ J, bit (P (F i) ∧ F i ≠ F a) := by
  let A := fun σ => pairEvent J L F P (x σ) (y σ)
  let D := fun i a => P (F i) ∧ F i ≠ F a
  let Z := ∑ i ∈ J, ∑ a ∈ J, bit (D i a)
  let p := E (fun σ => bit (A σ))
  have hk' : 0 < k := by linarith
  have hdirect : p ≤ Z * (1/(k*(k-1))) := by
    refine le_trans (union_bound (I := J) (P := A)
      (Q := fun i σ => ∃ a ∈ J, x σ = L i ∧ y σ = L a ∧ D i a) (fun _ h => h)) ?_
    unfold Z
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    refine le_trans (union_bound (I := J)
      (Q := fun a σ => x σ = L i ∧ y σ = L a ∧ D i a) (fun _ h => h)) ?_
    rw [sum_mul]
    refine sum_le_sum fun a _ => ?_
    by_cases hd : D i a
    · rw [bit_pos hd, one_mul]
      simp only [hd,and_true]
      exact two _ _
    · simp [hd,bit,E]
  let R := fun j a σ => (x σ = L a ∧ D a j) ∨ (y σ = L a ∧ D j a)
  have href (j : ι) : p ≤ ∑ a ∈ J, (bit (D a j) + bit (D j a)) * (1/k) := by
    refine le_trans (union_bound (I := J) (P := A) (Q := R j) ?_) ?_
    · rintro σ ⟨i, hi, a, ha, hx, hy, hP, hd⟩
      by_cases he : F i = F j
      · rw [he] at hP hd
        exact ⟨a, ha, Or.inr ⟨hy,hP,hd⟩⟩
      exact ⟨i, hi, Or.inl ⟨hx,hP,he⟩⟩
    refine sum_le_sum fun a _ => ?_
    calc
      _ ≤ E (fun σ => bit (x σ = L a ∧ D a j) - -bit (y σ = L a ∧ D j a)) := by
        apply E_mono
        intro σ
        unfold R bit
        split_ifs <;> first | linarith | tauto
      _ = _ := by
        rw [E_sub, show (fun σ => -bit (y σ = L a ∧ D j a)) =
          (fun σ => 0 - bit (y σ = L a ∧ D j a)) by simp, E_sub]
        by_cases h : D a j <;> by_cases g : D j a <;>
          simp only [h,g,and_true,and_false,bit_pos trivial,bit_neg (not_false),
            (one (L a)).1,(one (L a)).2] <;> simp [E]
        ring
  have hr := sum_le_sum (s := J) fun j _ => href j
  simp only [sum_const, nsmul_eq_mul, ← sum_mul, sum_add_distrib] at hr
  rw [sum_comm (f := fun j a => bit (D a j))] at hr
  change (J.card : ℝ) * p ≤ (Z + Z) * (1/k) at hr
  rw [← mul_div_assoc, le_div_iff₀ hk'] at hr
  rw [← mul_div_assoc, le_div_iff₀ (mul_pos hk' (show 0 < k-1 by linarith))] at hdirect
  have hp : 0 ≤ p := E_nn fun _ => bit_nn _
  change k * (k + J.card) * p ≤ 4 * Z
  linarith [mul_nonneg (mul_nonneg hp hk'.le) (sub_nonneg.mpr hk)]

variable {α : Type*} {w : ℕ}

def above (t : α → Fin w) (d : ℕ) (U : Finset α) : Finset α :=
  U.filter fun z => d < tick (t z)

def low (t : α → Fin w) (c r : ℕ) (U : Finset α) : Prop :=
  (above t c U).card ≤ r

theorem low_trace {c d : ℕ} (hd : d ≤ c) (t : α → Fin w) (r : ℕ) (U : Finset α) :
    low t c r (above t d U) ↔ low t c r U := by
  have he : above t c (above t d U) = above t c U := by
    ext z
    simp only [above, mem_filter, and_assoc]
    exact and_congr_right fun _ => and_iff_right_of_imp (lt_of_le_of_lt hd)
  rw [low,low,he]

theorem low_antitone (c r : ℕ) (U : Finset α) :
    Antitone (fun t : α → Fin w => low t c r U) := by
  intro s t h hlow
  apply le_trans _ hlow
  apply card_le_card
  intro z hz
  obtain ⟨hu, h'⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hu,h'.trans_le (Nat.succ_le_succ (h z))⟩

variable [DecidableEq α]

theorem trace_eq (t : α → Fin w) (d : ℕ) (U V : Finset α) :
    above t d U = above t d V ↔ ∀ z ∈ (V \ U) ∪ (U \ V), tick (t z) ≤ d := by
  constructor
  · intro h z hz
    have he := Finset.ext_iff.mp h z
    simp only [above, mem_filter] at he
    simp only [mem_union,mem_sdiff] at hz
    by_contra! hh
    tauto
  · intro h
    ext z
    simp only [above, mem_filter]
    by_cases hh : d < tick (t z)
    · have hn : z ∉ (V \ U) ∪ (U \ V) := fun hz => hh.not_ge (h z hz)
      simp only [mem_union,mem_sdiff] at hn
      tauto
    simp [hh]

theorem discrepancy_monotone (d : ℕ) (U V : Finset α) :
    Monotone (fun t : α → Fin w => above t d U ≠ above t d V) := by
  intro s t h hn he
  exact hn ((trace_eq s d U V).mpr fun z hz =>
    le_trans (Nat.succ_le_succ (h z)) ((trace_eq t d U V).mp he z hz))

variable [Fintype α] [NeZero w] [Fintype β] [DecidableEq β]

theorem discrepancy (d : ℕ) (hd : d ≤ w) (U V : Finset α) :
    E (fun t : α → Fin w => bit (above t d U ≠ above t d V)) =
      1 - ((d:ℝ)/w)^((V \ U).card + (U \ V).card) := by
  have hdj : Disjoint (V \ U) (U \ V) :=
    disjoint_left.mpr fun _ hz hz' => (mem_sdiff.mp hz).2 (mem_sdiff.mp hz').1
  rw [← card_union_of_disjoint hdj, ← all_by _ d hd, ← E_const (Ω := α → Fin w) 1, ← E_sub]
  apply congrArg E
  funext t
  simp only [ne_eq,trace_eq]
  unfold bit
  split_ifs <;> norm_num

theorem pair_count (J : Finset ι) (L : ι → β) (F : ι → γ) (P : γ → Prop)
    {x y : β} (h : x ≠ y) :
    let k := (Fintype.card β : ℝ)
    k * (k + J.card) * E (fun σ : Equiv.Perm β => bit (pairEvent J L F P (σ x) (σ y))) ≤
      4 * ∑ i ∈ J, ∑ a ∈ J, bit (P (F i) ∧ F i ≠ F a) :=
  count_slots J L F P (fun σ : Equiv.Perm β => σ x) (fun σ => σ y) _
    (by exact_mod_cast (show 2 ≤ Fintype.card β from Fintype.one_lt_card_iff.mpr ⟨x,y,h⟩))
    (fun a => ⟨E_perm_one x a,E_perm_one y a⟩) (E_perm_two h)

/-- Sparse bound for the first two ordinary slots. All sums are over indexed tails.
No lower bound on the count or injectivity of the labels is needed. -/
theorem sparse_pairs (I : Finset ι) (U : ι → Finset α) (S : Finset α)
    (L : ι → β) {x y : β} (h : x ≠ y) {d c : ℕ} (hd : d ≤ w) (hdc : d ≤ c)
    (r : ℕ) {B Q : ℝ} (hb : 0 ≤ B) (hc : count I U S ≤ Q)
    (hlow : ∀ i ∈ I.filter (fun i => U i ⊆ S),
      E (fun t : α → Fin w => bit (low t c r (U i))) ≤ B) :
    let J := I.filter fun i => U i ⊆ S
    let k := (Fintype.card β : ℝ)
    k * E (fun t : α → Fin w => E (fun σ : Equiv.Perm β =>
      bit (pairEvent J L (above t d ∘ U) (low t c r) (σ x) (σ y)))) ≤
      8 * B * ∑ i ∈ J, avg ((d:ℝ)/w) (S \ U i) (fun R =>
        cap k Q (count I U S) - cap k Q (count I U (R ∪ U i))) := by
  intro J k
  have hk : 0 < k := by
    have : Nonempty β := ⟨x⟩
    unfold k
    positivity
  have hw : (0:ℝ) < w := Nat.cast_pos.mpr (NeZero.pos w)
  have hq : (d:ℝ)/w ≤ 1 := (div_le_one hw).mpr (by exact_mod_cast hd)
  have ch := sparse_charge hk (show 0 ≤ (d:ℝ)/w by positivity) hq I U S hc
  let D := fun t : α → Fin w => fun i a =>
    bit (low t c r (above t d (U i)) ∧ above t d (U i) ≠ above t d (U a))
  have bd (i) (hi : i ∈ J) (a) : E (fun t => D t i a) ≤
      B * (1-((d:ℝ)/w)^((U a \ U i).card + (U i \ U a).card)) := by
    simp only [D,low_trace hdc]
    rw [← discrepancy d hd]
    exact (opposite _ _ (low_antitone c r (U i)) (discrepancy_monotone d (U i) (U a))).trans
      (mul_le_mul_of_nonneg_right (hlow i hi) (E_nn fun _ => bit_nn _))
  have scale (f : (α → Fin w) → ℝ) (b : ℝ) :
      b * E f = E (fun t => b * f t) := by unfold E; rw [← mul_div_assoc,mul_sum]
  apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg hk (count_nn I U S))
  rw [← mul_assoc, mul_comm _ k, scale]
  refine (E_mono fun t : α → Fin w =>
    pair_count J L (above t d ∘ U) (low t c r) h).trans ?_
  change E (fun t => 4 * ∑ i ∈ J, ∑ a ∈ J, D t i a) ≤ _
  rw [← scale, E_sum J (fun t i => ∑ a ∈ J, D t i a)]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left ch (show 0 ≤ 4 * B by positivity)).trans_eq
    (by dsimp only [J]; ring))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum,E_sum J (fun t => D t i)]
  exact sum_le_sum fun a _ => bd i hi a

end ErdosAsymptotic.Grid
