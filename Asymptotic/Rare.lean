module
public import Asymptotic.Distance

@[expose] public section

namespace ErdosAsymptotic.Distance
noncomputable section
open Finset
variable {α ι : Type*} [DecidableEq α]

def uses (J : Finset ι) (U : ι → Finset α) (x : α) : ℝ :=
  ∑ a ∈ J, if x ∈ U a then (1 : ℝ) else 0

/-- Unnormalized rare incidence mass, with ties classified as common. -/
def rare (J : Finset ι) (U : ι → Finset α) (S : Finset α) : ℝ :=
  ∑ x ∈ S, if 2 * uses J U x < J.card then uses J U x else 0

theorem uses_nonneg (J : Finset ι) (U : ι → Finset α) (x : α) : 0 ≤ uses J U x :=
  sum_nonneg fun _ _ => by split <;> norm_num

theorem rare_nonneg (J : Finset ι) (U : ι → Finset α) (S : Finset α) :
    0 ≤ rare J U S :=
  sum_nonneg fun _ _ => by split; exact uses_nonneg _ _ _; exact le_rfl

theorem rare_local (J : Finset ι) (U : ι → Finset α) (T : Finset α) (x : α) :
    (if 2 * uses J U x < J.card then uses J U x else 0) ≤
      ∑ a ∈ J, ((if x ∈ U a \ T then (1 : ℝ) else 0) +
        (if x ∈ T \ U a then (1 : ℝ) else 0)) := by
  by_cases hx : x ∈ T
  · have he : (∑ a ∈ J, ((if x ∈ U a \ T then (1 : ℝ) else 0) +
        (if x ∈ T \ U a then (1 : ℝ) else 0))) = (J.card : ℝ) - uses J U x := by
      calc
        _ = ∑ a ∈ J, ((1 : ℝ) - (if x ∈ U a then 1 else 0)) := by
          refine sum_congr rfl fun i _ => ?_
          by_cases hi : x ∈ U i <;> simp [hx, hi]
        _ = _ := by simp [sum_sub_distrib, uses]
    split
    · linarith
    · exact sum_nonneg fun a _ => by split_ifs <;> norm_num
  · simp only [mem_sdiff, hx, not_false_eq_true, and_true, false_and, ↓reduceIte, add_zero]
    split
    · exact le_rfl
    · exact uses_nonneg J U x

theorem rare_le_twice (I : Finset ι) (U : ι → Finset α) (T S : Finset α)
    (hsize : ∀ a ∈ I, (U a).card = T.card) :
    rare (I.filter (fun a => U a ⊆ S)) U S ≤ 2 * mass I U T S := by
  let J := I.filter (fun a => U a ⊆ S)
  have hm : mass I U T S = ∑ a ∈ J, dist T (U a) := by
    unfold J
    rw [sum_filter]; rfl
  rw [hm, mul_sum]
  refine (sum_le_sum (s := S) (fun x _ => rare_local J U T x)).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  have hsize' := hsize i (mem_filter.mp hi).1
  have he : (T \ U i).card = (U i \ T).card := by
    have h₁ := card_sdiff_add_card T (U i)
    have h₂ := card_sdiff_add_card (U i) T
    rw [union_comm] at h₁
    omega
  have bound (W : Finset α) :
      (∑ x ∈ S, if x ∈ W then (1 : ℝ) else 0) ≤ (W.card : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact Nat.cast_le.mpr (card_le_card fun x hx => (mem_filter.mp hx).2)
  rw [sum_add_distrib]
  refine (add_le_add (bound _) (bound _)).trans ?_
  rw [he, two_mul]
  exact le_rfl

/-- A convenient division-free form of the dense-case bound.
Write C for the count and R for the rare mass. It gives C times the summed
loss at least s min(1,R²/s²)/16. In the paper s = k² and R/s = qρ. -/
theorem dense_charge (I : Finset ι) (U : ι → Finset α) (T S : Finset α)
    (hsize : ∀ a ∈ I, (U a).card = T.card) {s : ℝ} (hs : 0 < s) :
    s * min 1 ((rare (I.filter (fun a => U a ⊆ S)) U S / s)^2) ≤
      16 * count I U S * ∑ x ∈ S \ T,
        (potential s (mass I U T S) - potential s (mass I U T (S.erase x))) := by
  let a := mass I U T S
  let b := rare (I.filter (fun i => U i ⊆ S)) U S
  have ha : 0 ≤ a := mass_nonneg _ _ _ _
  have hb : 0 ≤ b := rare_nonneg _ _ _
  have hba : b ≤ 2*a := rare_le_twice I U T S hsize
  have hsa : 0 < s+a := by positivity
  have h1 : min 1 ((b / s)^2) ≤ 16 * (potential s a)^2 := by
    by_cases hl : a ≤ s
    · have h2 : b/s ≤ 4 * potential s a := by
        unfold potential
        rw [← mul_div_assoc, div_le_div_iff₀ hs hsa]
        nlinarith [mul_le_mul_of_nonneg_left hl hb, mul_le_mul_of_nonneg_right hba hs.le]
      apply min_le_of_right_le
      nlinarith [sq_le_sq' (by linarith [div_nonneg hb hs.le] : -(4 * potential s a) ≤ b/s) h2]
    · have h2 : 1/2 ≤ potential s a := by
        unfold potential
        rw [le_div_iff₀ hsa]
        linarith
      apply min_le_of_left_le
      nlinarith
  have hd := distance_charge I U T S hs
  calc
    _ ≤ s * (16 * (potential s a)^2) := mul_le_mul_of_nonneg_left h1 hs.le
    _ = 16 * (s * (potential s a)^2) := by ring
    _ ≤ _ := by
      rw [mul_assoc 16 (count I U S)]
      exact mul_le_mul_of_nonneg_left hd (by norm_num)

end
end ErdosAsymptotic.Distance
