import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The weighted deletion potential, Sections 3 and 6. Index the active
rows by ι, the points by α. P a x means that row a contains x outside
the planted row. The rows may coincide and have unequal sizes. -/
namespace ContactEstimates
open Finset

theorem cap_drop (B M z : ℝ) (hb : 0 < B) (hz : 0 ≤ z) (hu : z ≤ M) :
    B / (B + M)^2 * z ≤ M / (B + M) - (M - z) / (B + (M - z)) := by
  have hm := hz.trans hu
  have hd := sub_nonneg.mpr hu
  have hbm : 0 < B + M := add_pos_of_pos_of_nonneg hb hm
  have hdz : 0 < B + (M - z) := add_pos_of_pos_of_nonneg hb hd
  calc
    _ = (B * z) / ((B + M) * (B + M)) := by rw [sq, div_mul_eq_mul_div]
    _ ≤ (B * z) / ((B + M) * (B + (M - z))) := by
      apply div_le_div_of_nonneg_left (mul_nonneg hb.le hz) (mul_pos hbm hdz)
      exact mul_le_mul_of_nonneg_left (add_le_add_right (sub_le_self M hz) _) hbm.le
    _ = _ := by field_simp; ring

variable {ι α : Type*} [Fintype ι] [Fintype α]
variable (P : ι → α → Prop) [DecidableRel' : ∀ a x, Decidable (P a x)]
variable (s : α → ℝ) (w : ι → ℝ)
def dist (a : ι) : ℝ := ∑ x, if P a x then s x else 0
def lost (x : α) : ℝ := ∑ a, if P a x then w a * dist P s a else 0
def potential : ℝ := ∑ a, w a * dist P s a

theorem square_identity :
    ∑ x, s x * lost P s w x = ∑ a, w a * dist P s a ^ 2 := by
  unfold lost
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  calc
    _ = ∑ x, (if P a x then s x else 0) * (w a * dist P s a) := by
      refine sum_congr rfl fun x _ => ?_
      split <;> simp
    _ = dist P s a * (w a * dist P s a) := by rw [← sum_mul]; rfl
    _ = _ := by ring

noncomputable def dropSum (B : ℝ) : ℝ :=
  ∑ x, s x * (potential P s w / (B + potential P s w) -
    (potential P s w - lost P s w x) / (B + (potential P s w - lost P s w x)))

theorem weighted_drop (hs : ∀ x, 0 ≤ s x) (hw : ∀ a, 0 ≤ w a) (B : ℝ) (hb : 0 < B) :
    B / (B + potential P s w)^2 * (∑ a, w a * dist P s a ^ 2) ≤ dropSum P s w B := by
  have ha (a : ι) : 0 ≤ w a * dist P s a := by
    apply mul_nonneg (hw a)
    unfold dist
    refine sum_nonneg fun x _ => ?_
    split
    · exact hs x
    · exact le_rfl
  rw [← square_identity, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hz : 0 ≤ lost P s w x := by
    unfold lost
    refine sum_nonneg fun a _ => ?_
    split
    · exact ha a
    · exact le_rfl
  have hu : lost P s w x ≤ potential P s w := by
    unfold lost potential
    refine sum_le_sum fun a _ => ?_
    split
    · exact le_rfl
    · exact ha a
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (cap_drop _ _ _ hb hz hu) (hs x)

theorem weighted_cauchy (hw : ∀ a, 0 ≤ w a) :
    potential P s w ^ 2 ≤ (∑ a, w a) * ∑ a, w a * dist P s a ^ 2 := by
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun a _ => hw a)
    (fun a _ => mul_nonneg (hw a) (sq_nonneg _)) (fun a _ => le_of_eq (by ring))

theorem weighted_bound (hs : ∀ x, 0 ≤ s x) (hw : ∀ a, 0 ≤ w a) (B : ℝ) (hb : 0 < B) :
    B * (potential P s w / (B + potential P s w)) ^ 2 ≤
      (∑ a, w a) * dropSum P s w B := by
  calc
    _ = B / (B + potential P s w)^2 * potential P s w ^ 2 := by
      rw [div_pow, div_mul_eq_mul_div, mul_div_assoc]
    _ ≤ B / (B + potential P s w)^2 * ((∑ a, w a) * ∑ a, w a * dist P s a ^ 2) :=
      mul_le_mul_of_nonneg_left (weighted_cauchy P s w hw) (by positivity)
    _ ≤ _ := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (weighted_drop P s w hs hw B hb)
        (sum_nonneg fun a _ => hw a)

#print axioms cap_drop
#print axioms square_identity
#print axioms weighted_drop
#print axioms weighted_cauchy
#print axioms weighted_bound
end ContactEstimates
