module
public import Asymptotic.Common
public import Asymptotic.Low
public import Asymptotic.RareSlots

@[expose] public section
noncomputable section
namespace ErdosAsymptotic.Grid
open Finset Distance Late Prefix
variable {α β ι : Type*} {w c d : ℕ}

/-- Ordinary slots with labels X, indexed tails and three strict maxima.
Only the realized tails must be counted, and indices can have equal tails. -/
def triple (J : Finset ι) (U : ι → Finset α) (L : ι → β)
    (X : Fin 3 → β) (d c : ℕ) (t : α → Fin w) (σ : Equiv.Perm β) : Prop :=
  ∃ (f : Fin 3 → ι) (y : Fin 3 → α), Function.Injective y ∧ low t c 1 (U (f 0)) ∧
    ∀ i, f i ∈ J ∧ σ (X i) = L (f i) ∧ y i ∈ U (f i) ∧
      d < tick (t (y i)) ∧ ∀ p ∈ U (f i), p ≠ y i → tick (t p) < tick (t (y i))

variable {J : Finset ι} {U : ι → Finset α} {L : ι → β} {X : Fin 3 → β}
  {t : α → Fin w} {σ : Equiv.Perm β}

theorem to_pair (hd : d ≤ c) (h : triple J U L X d c t σ) :
    pairEvent J L (above t d ∘ U) (low t c 1) (σ (X 0)) (σ (X 1)) := by
  obtain ⟨f,y,hi,hl,hh⟩ := h
  obtain ⟨h₀,e₀,m₀,d₀,a₀⟩ := hh 0
  obtain ⟨h₁,e₁,m₁,d₁,a₁⟩ := hh 1
  refine ⟨f 0,h₀,f 1,h₁,e₀,e₁,(low_trace hd _ _ _).mpr hl,?_⟩
  intro he
  simp only [Function.comp_apply] at he
  have hx : y 0 ∈ above t d (U (f 1)) := he ▸
    (show y 0 ∈ (above t d ∘ U) (f 0) from mem_filter.mpr ⟨m₀,d₀⟩)
  have hy : y 1 ∈ above t d (U (f 0)) := he.symm ▸
    (show y 1 ∈ (above t d ∘ U) (f 1) from mem_filter.mpr ⟨m₁,d₁⟩)
  have hn := hi.ne (by decide : (0:Fin 3) ≠ 1)
  exact (a₀ _ (mem_filter.mp hy).1 hn.symm).not_ge (a₁ _ (mem_filter.mp hx).1 hn).le

def missAt (J : Finset ι) (U : ι → Finset α) (L : ι → β)
    (F : ι → Finset α) (C : Finset α) (c d : ℕ) (x : β)
    (t : α → Fin w) (σ : Equiv.Perm β) :=
  ∃ p ∈ C, missed J U L F c d x p t σ

def rareAt (J : Finset ι) (U : ι → Finset α) (L : ι → β)
    (C : Finset α) (c d : ℕ) (x y : β) (t : α → Fin w) (σ : Equiv.Perm β) :=
  low t c 1 C ∧ rareEvent J U C L d t (σ x) (σ y)

theorem dense_cover (C : Finset α) (hd : d ≤ c) (h : triple J U L X d c t σ) :
    missAt J U L U C c d (X 0) t σ ∨
    (∃ i ∈ (univ : Finset (Fin 3)), missAt J U L (fun _ => C) C c d (X i) t σ) ∨
    rareAt J U L C c d (X 0) (X 1) t σ ∨
    rareAt J U L C c d (X 0) (X 2) t σ ∨
    rareAt J U L C c d (X 1) (X 2) t σ := by
  classical
  obtain ⟨f,y,hi,hl,hh⟩ := h
  by_cases hc : low t c 1 C
  case neg =>
    left
    by_contra hn
    apply hc
    refine le_trans (card_le_card ?_) hl
    intro p hp
    obtain ⟨hm,hp⟩ := mem_filter.mp hp
    apply mem_filter.mpr
    refine ⟨?_,hp⟩
    by_contra hno
    exact hn ⟨p,hm,lt_of_le_of_lt hd hp,f 0,(hh 0).1,hno,(hh 0).2.1,hl⟩
  right
  by_cases miss : ∃ i ∈ (univ : Finset (Fin 3)), missAt J U L (fun _ => C) C c d (X i) t σ
  · exact Or.inl miss
  right
  have keep (i a : Fin 3) (hp : y i ∈ C) : y i ∈ U (f a) := by
    by_contra hn
    exact miss ⟨a,mem_univ _,y i,hp,(hh i).2.2.2.1,f a,(hh a).1,hn,(hh a).2.1,hc⟩
  have notTwo {i a : Fin 3} (hne : i ≠ a) (hp : y i ∈ C) : y a ∉ C := by
    intro hq
    have less := (hh i).2.2.2.2 _ (keep a i hq) (hi.ne hne.symm)
    exact less.not_ge ((hh a).2.2.2.2 _ (keep i a hp) (hi.ne hne)).le
  have pair {i a : Fin 3} (hne : i ≠ a) (hp : y i ∉ C) (hq : y a ∉ C) :
      rareAt J U L C c d (X i) (X a) t σ :=
    ⟨hc,f i,(hh i).1,y i,(hh i).2.2.1,f a,(hh a).1,y a,(hh a).2.2.1,hp,hq,
      hi.ne hne,(hh i).2.1,(hh a).2.1,(hh i).2.2.2.1,(hh a).2.2.2.1⟩
  by_cases h₀ : y 0 ∈ C
  · exact Or.inr (Or.inr (pair (by decide) (notTwo (by decide) h₀) (notTwo (by decide) h₀)))
  by_cases h₁ : y 1 ∈ C
  · exact Or.inr (Or.inl (pair (by decide) h₀ (notTwo (by decide) h₁)))
  exact Or.inl (pair (by decide) h₀ h₁)

variable [DecidableEq α] [Fintype α] [Fintype β] [DecidableEq β] [NeZero w]

theorem many_common (I : Finset ι) (U : ι → Finset α) (S : Finset α)
    (L : ι → β) (X : Fin 3 → β) (inj : Function.Injective X)
    (hdc : d ≤ c) (hd : d ≤ w)
    {k H D B : ℝ} (hk : k = Fintype.card β) (hk2 : 2 ≤ k)
    (hδ : 1 - (d:ℝ)/w ≤ D/k) (hb : 0 ≤ B) (hh : 0 ≤ H)
    (hH : H ≤ count I U S) (hcap : k ≤ H * B)
    (ht : ∀ i ∈ I, E (fun t : α → Fin w => bit (low t c 1 (U i))) ≤ B)
    (hl : E (fun t : α → Fin w => bit (low t c 1 (common I U S))) ≤ B) :
    let J := I.filter fun i => U i ⊆ S
    joint (triple (w := w) J U L X d c) ≤
      4*D*B/k^2 * omission I U H S + 3*(1+2*D^2)*B * penalty I U (k^2) S := by
  intro J
  let C := common I U S
  let m := fun (i : Fin 3) => missAt (w := w) J U L (fun _ => C) C c d (X i)
  let r := fun (i a : Fin 3) => rareAt (w := w) J U L C c d (X i) (X a)
  let M := (1-(d:ℝ)/w)*B/k * omission I U H S
  let R := B * ((1+2*D^2) * penalty I U (k^2) S)
  have hk' : 0 < k := by linarith
  have hδ' : 0 ≤ 1-(d:ℝ)/w := sub_nonneg.mpr
    ((div_le_one (Nat.cast_pos.mpr (NeZero.pos w))).mpr (by exact_mod_cast hd))
  have hM (i : Fin 3) : joint (m i) ≤ M := by
    unfold M
    rw [hk]
    exact sum_missed I U S L (fun _ => C) c hd (X i) hb
      (fun _ _ => hl) hh hH (hk ▸ hcap)
  have h₀ : joint (missAt (w := w) J U L U C c d (X 0)) ≤ M := by
    unfold M
    rw [hk]
    exact sum_missed I U S L U c hd (X 0) hb
      (fun i hi => ht i (mem_filter.mp hi).1) hh hH (hk ▸ hcap)
  have hR (i a : Fin 3) (h : i ≠ a) : joint (r i a) ≤ R := by
    refine (rare_slots J U S L (fun _ hi => (mem_filter.mp hi).2)
      (inj.ne h) hd hl).trans ?_
    rw [← hk]
    exact mul_le_mul_of_nonneg_left (rare_cap hk2 hδ' hδ) hb
  have hu : joint (fun t σ => ∃ i ∈ univ, m i t σ) ≤ 3*M := by
    refine (joint_union (Q := m) (fun _ _ h => h)).trans ?_
    refine (sum_le_sum (s := univ) (fun i _ => hM i)).trans_eq ?_
    simp [nsmul_eq_mul]
  have bnd : joint (triple (w := w) J U L X d c) ≤ M + (3*M + (R + (R + R))) := by
    refine (joint_mono (fun _ _ => dense_cover C hdc)).trans ?_
    refine (joint_or _ _).trans (add_le_add h₀ ?_)
    refine (joint_or _ _).trans (add_le_add hu ?_)
    refine (joint_or _ _).trans (add_le_add (hR 0 1 (by decide)) ?_)
    exact (joint_or _ _).trans (add_le_add (hR 0 2 (by decide)) (hR 1 2 (by decide)))
  have hM' : M ≤ D/k*B/k * omission I U H S := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hδ hb) hk'.le)
    (omission_nn I U S hh)
  refine bnd.trans ?_
  unfold R
  rw [show 4*D*B/k^2 * omission I U H S = 4*(D/k*B/k * omission I U H S) by ring]
  linarith

def gap (I : Finset ι) (U : ι → Finset α) (k H r : ℝ) (S : Finset α) :=
  ∑ i ∈ I.filter (fun a => U a ⊆ S), avg r (S \ U i) (fun R =>
    cap k H (count I U S) - cap k H (count I U (R ∪ U i)))

omit [Fintype α] in
theorem gap_nn (I : Finset ι) (U : ι → Finset α) {k H r : ℝ}
    (hk : 0 < k) (hh : 0 ≤ H) (hr : 0 ≤ r) (hr' : r ≤ 1) (S : Finset α) :
    0 ≤ gap I U k H r S := by
  unfold gap
  refine sum_nonneg fun i hi => (avg_const r (S \ U i) 0).symm.trans_le ?_
  apply avg_mono hr hr'
  intro R hR
  have hs : R ∪ U i ⊆ S := union_subset (hR.trans sdiff_subset) (mem_filter.mp hi).2
  exact sub_nonneg.mpr (sub_le_sub (Real.log_le_log
    (add_pos_of_pos_of_nonneg hk (le_min hh (count_nn _ _ _)))
    (add_le_add le_rfl (min_le_min le_rfl (count_mono I U hs)))) le_rfl)

/-- A single ordinary triple, with both the sparse and dense fees.
All probabilities are over the actual uniform marks and the same
permutation of the labels. -/
theorem ordinary_triple (I : Finset ι) (U : ι → Finset α) (S : Finset α)
    (L : ι → β) (X : Fin 3 → β) (inj : Function.Injective X)
    (hdc : d ≤ c) (hc : 0 < c) (hw : c ≤ w)
    {k H j D B : ℝ} (hk : k = Fintype.card β) (hk2 : 2 ≤ k)
    (width : ∀ i ∈ I, ((U i).card : ℝ) = k-1)
    (hj : 0 < j) (hδ : 1 - (d:ℝ)/w ≤ D/k) (hh : 0 < H) (hcap : k ≤ H * B)
    (hB : Real.exp (-((w:ℝ)-c)/w * (k-1-k/j)) * (1+2*k*((w:ℝ)-c)/c) ≤ B) :
    let J := I.filter fun i => U i ⊆ S
    joint (triple (w := w) J U L X d c) ≤
      8*B/k * gap I U k H ((d:ℝ)/w) S +
      (j+4*D)*B/k^2 * omission I U H S +
      3*(1+2*D^2)*B * penalty I U (k^2) S := by
  intro J
  have hk' : 0 < k := by linarith
  have hb : 0 ≤ B := by by_contra! h; nlinarith
  have hd := hdc.trans hw
  have hr : (d:ℝ)/w ≤ 1 := (div_le_one (Nat.cast_pos.mpr (NeZero.pos w))).mpr
    (by exact_mod_cast hd)
  have hD : 0 ≤ D := by simpa using (le_div_iff₀ hk').mp ((sub_nonneg.mpr hr).trans hδ)
  have ht (i : ι) (hi : i ∈ I) : E (fun t : α → Fin w => bit (low t c 1 (U i))) ≤ B :=
    (low_one_uniform (U i) hc hw (by rw [width _ hi]; exact sub_le_self _ (by positivity))
      (by rw [width _ hi]; linarith)).trans hB
  have hg := gap_nn I U hk' hh.le (by positivity : 0 ≤ (d:ℝ)/w) hr S
  have ho := omission_nn I U S hh.le
  have hm : 0 ≤ penalty I U (k^2) S := le_min zero_le_one (sq_nonneg _)
  rcases le_total (count I U S) H with h|h
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀ hk',mul_comm _ k]
    refine le_trans (mul_le_mul_of_nonneg_left
      (joint_mono fun _ _ => to_pair hdc) hk'.le) ?_
    rw [hk]
    exact sparse_pairs I U S L (inj.ne (show (0:Fin 3) ≠ 1 by decide))
      hd hdc 1 hb h (fun i hi => ht i (mem_filter.mp hi).1)
  have hl := common_size I U S width hh h
  by_cases few : ((common I U S).card:ℝ) < k-1-k/j
  · have h₁ : joint (triple (w := w) J U L X d c) ≤ 1 := by
      refine (E_mono fun t => ?_).trans_eq (E_const _)
      exact (E_mono (fun σ => show bit (triple J U L X d c t σ) ≤ 1 from
        (bit_le (fun _ => trivial)).trans_eq (bit_pos trivial))).trans_eq (E_const _)
    refine (h₁.trans (few_common I U S hk' hj hb hcap width hh h few)).trans ?_
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hb)
      (sq_nonneg _)) ho
  have hlow := (low_one_uniform (common I U S) hc hw (le_of_not_gt few) hl.1).trans hB
  refine (many_common I U S L X inj hdc hd hk hk2 hδ hb hh.le h hcap ht hlow).trans ?_
  refine add_le_add_left ?_ _
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hj.le) hb) (sq_nonneg _)) ho

end ErdosAsymptotic.Grid
