module
public import Asymptotic.PairCount
public import Asymptotic.Rare

@[expose] public section
noncomputable section
namespace ErdosAsymptotic.Grid
open Finset Distance Late

variable {α β ι : Type*} {w : ℕ}

/-- At specified labels, two incidences of distinct marked points outside
the common set. Both the tails and the points may have multiple witnesses. -/
def rareEvent (J : Finset ι) (U : ι → Finset α) (Cmn : Finset α) (L : ι → β)
    (d : ℕ) (t : α → Fin w) (x y : β) : Prop :=
  ∃ i ∈ J, ∃ p ∈ U i, ∃ a ∈ J, ∃ q ∈ U a, p ∉ Cmn ∧ q ∉ Cmn ∧
    p ≠ q ∧ x = L i ∧ y = L a ∧ d < tick (t p) ∧ d < tick (t q)

variable [DecidableEq α]

def incidences (J : Finset ι) (U : ι → Finset α) (S Cmn : Finset α) : Finset (α × ι) :=
  ((S \ Cmn) ×ˢ J).filter fun z => z.1 ∈ U z.2

theorem card_incidences (J : Finset ι) (U : ι → Finset α) (S : Finset α) :
    let Cmn := S.filter fun p => (J.card : ℝ) ≤ 2 * uses J U p
    ((incidences J U S Cmn).card : ℝ) = rare J U S := by
  intro Cmn
  have he : S \ Cmn = S.filter fun p => 2 * uses J U p < (J.card : ℝ) := by
    ext p
    by_cases hp : p ∈ S <;> simp [Cmn,hp]
  have hcard (A : Finset (α × ι)) : (A.card : ℝ) = ∑ _z ∈ A, (1:ℝ) := by simp
  rw [hcard,incidences,sum_filter,sum_product,he,sum_filter]
  rfl

variable [Fintype α] [NeZero w]

theorem two_high {p q : α} (h : p ≠ q) {d : ℕ} (hd : d ≤ w) :
    E (fun t : α → Fin w => bit (d < tick (t p) ∧ d < tick (t q))) =
      (1-(d:ℝ)/w)^2 := by
  have H := hits ({p,q} : Finset α) (fun z => {z})
    (by intro a b hab; simpa using hab) (fun i : Fin w => d < tick i)
  have he (i : Fin w) : bit (d < tick i) = 1 - bit (tick i ≤ d) := by
    by_cases h' : d < tick i <;> simp [bit,h',show tick i ≤ d ↔ ¬d < tick i from not_lt.symm]
  have hp : E (fun i : Fin w => bit (d < tick i)) = 1 - (d:ℝ)/w := by
    simp_rw [he,E_sub,E_const,tick_cdf,min_eq_left hd]
  simpa [h,hp,sq] using H

variable [Fintype β] [DecidableEq β]

theorem rare_mark_pair (Cmn : Finset α) {x y : β} (h : x ≠ y)
    {d c r : ℕ} (hd : d ≤ w) {B : ℝ}
    (hlow : E (fun t : α → Fin w => bit (low t c r Cmn)) ≤ B)
    (p q : α) (i a : β) :
    let k := (Fintype.card β : ℝ)
    E (fun z : (α → Fin w) × Equiv.Perm β =>
      bit ((low z.1 c r Cmn ∧ (p ≠ q ∧ d < tick (z.1 p) ∧ d < tick (z.1 q))) ∧
        (z.2 x = i ∧ z.2 y = a))) ≤ B * (1-(d:ℝ)/w)^2 * (1/(k*(k-1))) := by
  intro k
  let P := fun t : α → Fin w => low t c r Cmn
  let Q := fun t : α → Fin w => p ≠ q ∧ d < tick (t p) ∧ d < tick (t q)
  have hQ : Monotone Q := by
    rintro s t hst ⟨hpq,hp,hq⟩
    exact ⟨hpq,hp.trans_le (Nat.succ_le_succ (hst p)),hq.trans_le (Nat.succ_le_succ (hst q))⟩
  have hprob : E (fun t => bit (Q t)) ≤ (1-(d:ℝ)/w)^2 := by
    by_cases hh : p = q
    · simp [Q,hh,bit,sq_nonneg]
    simp only [Q,hh,ne_eq,not_false_eq_true,true_and]
    exact (two_high hh hd).le
  have hb := (E_nn fun t : α → Fin w => bit_nn (P t)).trans hlow
  have ht := (opposite P Q (low_antitone _ _ _) hQ).trans
    (mul_le_mul hlow hprob (E_nn fun _ => bit_nn _) hb)
  rw [E_pair]
  change E (fun t => E (fun σ : Equiv.Perm β =>
    bit ((P t ∧ Q t) ∧ (σ x = i ∧ σ y = a)))) ≤ _
  simp_rw [bit_and (P _ ∧ Q _) (_ ∧ _),E_left]
  rw [E_right]
  exact mul_le_mul ht (E_perm_two h i a) (E_nn fun _ => bit_nn _) (by positivity)

theorem rare_slots_card (J : Finset ι) (U : ι → Finset α) (S Cmn : Finset α) (L : ι → β)
    (hs : ∀ i ∈ J, U i ⊆ S) {x y : β} (h : x ≠ y) {d c r : ℕ} (hd : d ≤ w)
    {B : ℝ} (hlow : E (fun t : α → Fin w => bit (low t c r Cmn)) ≤ B) :
    let k := (Fintype.card β : ℝ)
    let R := ((incidences J U S Cmn).card : ℝ)
    E (fun t : α → Fin w => E (fun σ : Equiv.Perm β =>
      bit (low t c r Cmn ∧ rareEvent J U Cmn L d t (σ x) (σ y)))) ≤
      B * min 1 ((R * (1-(d:ℝ)/w))^2 / (k*(k-1))) := by
  intro k R
  have hb := (E_nn fun t : α → Fin w => bit_nn (low t c r Cmn)).trans hlow
  rw [mul_min_of_nonneg _ _ hb,mul_one]
  apply le_min
  · refine le_trans (E_mono fun t => ?_) hlow
    rw [← E_const (Ω := Equiv.Perm β) (bit _)]
    exact E_mono fun _ => bit_le And.left
  let A := incidences J U S Cmn
  let P := fun z : (α → Fin w) × Equiv.Perm β =>
    low z.1 c r Cmn ∧ rareEvent J U Cmn L d z.1 (z.2 x) (z.2 y)
  let Q := fun e : (α × ι) × (α × ι) => fun z : (α → Fin w) × Equiv.Perm β =>
    (low z.1 c r Cmn ∧ (e.1.1 ≠ e.2.1 ∧ d < tick (z.1 e.1.1) ∧ d < tick (z.1 e.2.1))) ∧
      (z.2 x = L e.1.2 ∧ z.2 y = L e.2.2)
  have ho : ∀ z, P z → ∃ e ∈ A ×ˢ A, Q e z := by
    rintro z ⟨hl,i,hi,p,hp,a,ha,q,hq,hp',hq',hpq,hx,hy,h₁,h₂⟩
    have hi' : (p,i) ∈ A := mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hs i hi hp,hp'⟩,hi⟩,hp⟩
    have ha' : (q,a) ∈ A := mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hs a ha hq,hq'⟩,ha⟩,hq⟩
    exact ⟨((p,i),(q,a)),mem_product.mpr ⟨hi',ha'⟩,⟨hl,hpq,h₁,h₂⟩,hx,hy⟩
  rw [← E_pair (fun z => bit (P z))]
  refine (union_bound ho).trans ?_
  refine le_trans (sum_le_sum fun e _ =>
    rare_mark_pair Cmn h hd hlow e.1.1 e.2.1 (L e.1.2) (L e.2.2)) ?_
  rw [sum_const,card_product,nsmul_eq_mul,Nat.cast_mul]
  dsimp only [k,R,A]
  exact le_of_eq (by ring)

theorem rare_slots (J : Finset ι) (U : ι → Finset α) (S : Finset α) (L : ι → β)
    (hs : ∀ i ∈ J, U i ⊆ S) {x y : β} (h : x ≠ y) {d c r : ℕ} (hd : d ≤ w)
    {B : ℝ} :
    let k := (Fintype.card β : ℝ)
    let Cmn := S.filter fun p => (J.card : ℝ) ≤ 2 * uses J U p
    E (fun t : α → Fin w => bit (low t c r Cmn)) ≤ B →
    E (fun t : α → Fin w => E (fun σ : Equiv.Perm β =>
      bit (low t c r Cmn ∧ rareEvent J U Cmn L d t (σ x) (σ y)))) ≤
      B * min 1 ((rare J U S * (1-(d:ℝ)/w))^2 / (k*(k-1))) := by
  intro k Cmn hlow
  rw [← card_incidences]
  exact rare_slots_card J U S Cmn L hs h hd hlow

/-- Convert the marked pair bound to the squared penalty in the distance charge. -/
theorem rare_cap {k R δ D : ℝ} (hk : 2 ≤ k) (hδ : 0 ≤ δ) (hd : δ ≤ D/k) :
    min 1 ((R * δ)^2 / (k * (k-1))) ≤
      (1+2*D^2) * min 1 ((R / k^2)^2) := by
  have hk' : 0 < k := by linarith
  have hk1 : 0 < k-1 := by linarith
  rw [mul_min_of_nonneg _ _ (show 0 ≤ 1 + 2*D^2 by positivity), mul_one]
  apply le_min
  · exact min_le_of_left_le (le_add_of_nonneg_right (by positivity))
  apply min_le_of_right_le
  calc
    _ ≤ (R * (D/k))^2 / (k*(k-1)) := by
      rw [mul_pow,mul_pow]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ hd 2)
        (sq_nonneg _)) (by positivity)
    _ ≤ (2 * D^2) * (R / k^2)^2 := by
      field_simp
      nlinarith [mul_nonneg (show 0 ≤ D^2 * R^2 by positivity) (sub_nonneg.mpr hk)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (sq_nonneg _)

end ErdosAsymptotic.Grid
