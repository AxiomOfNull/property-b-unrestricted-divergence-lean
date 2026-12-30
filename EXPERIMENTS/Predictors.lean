import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! The mixed predictor estimate of Section 13.
The index a is the shared record. Indices b,c are the two other
subrecords, and x is the vertex being predicted. Matrices are extended
by zeros on forbidden tuples. All bounds below are finite. -/
namespace ContactEstimates
open Finset
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

theorem sparse_slice (v : γ → ℝ) (t R : ℝ)
    (h : ∀ x, v x = 0 ∨ t ≤ v x) (hn : ∀ x, 0 ≤ v x)
    (hs : ∑ x, v x ^ 2 ≤ R) :
    t * ∑ x, v x ≤ R := by
  rw [mul_sum]
  refine le_trans (sum_le_sum fun x _ => ?_) hs
  rcases h x with hx | hx
  · simp [hx]
  · rw [sq]
    exact mul_le_mul_of_nonneg_right hx (hn x)

theorem gram_slice (m : β → γ → ℝ) (R C : ℝ)
    (hn : ∀ b x, 0 ≤ m b x) (hr : ∀ b, ∑ x, m b x ≤ R)
    (hc : ∀ x, ∑ b, m b x ≤ C) (hR : 0 ≤ R) (b : β) :
    (∑ c, (∑ x, m b x * m c x) ^ 2) ≤ R * C * ∑ x, m b x ^ 2 := by
  calc
    _ ≤ ∑ c, R * ∑ x, m c x * m b x ^ 2 := by
      refine sum_le_sum fun c _ => ?_
      have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul
        (r := fun x => m b x * m c x) (f := m c)
        (g := fun x => m c x * m b x ^ 2) univ
        (fun x _ => hn c x) (fun x _ => mul_nonneg (hn c x) (sq_nonneg _))
        (fun x _ => le_of_eq (by ring))
      exact hcs.trans (mul_le_mul_of_nonneg_right (hr c)
        (sum_nonneg fun x _ => mul_nonneg (hn c x) (sq_nonneg _)))
    _ = R * ∑ x, (∑ c, m c x) * m b x ^ 2 := by
      rw [← mul_sum, sum_comm]
      simp_rw [sum_mul]
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hR
      rw [mul_sum]
      exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hc x) (sq_nonneg _)

theorem mixed_predictors (m : α → β → γ → ℝ)
    (q : α × β × β → ℝ) (R C : ℝ)
    (hn : ∀ a b x, 0 ≤ m a b x) (hr : ∀ a b, ∑ x, m a b x ≤ R)
    (hc : ∀ a x, ∑ b, m a b x ≤ C) (hR : 0 ≤ R) :
    (∑ v : α × β × β, q v * ∑ x, m v.1 v.2.1 x * m v.1 v.2.2 x) ^ 2 ≤
    (∑ v, q v ^ 2) * (R * C * ∑ a, ∑ b, ∑ x, m a b x ^ 2) := by
  refine (sum_mul_sq_le_sq_mul_sq _ q _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => sq_nonneg _)
  simp only [Fintype.sum_prod_type]
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun b _ => gram_slice (m a) R C (hn a) (hr a) (hc a) hR b

#print axioms sparse_slice
#print axioms gram_slice
#print axioms mixed_predictors
end ContactEstimates
