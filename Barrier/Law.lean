import Asymptotic.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
namespace Barrier
open Finset ErdosAsymptotic.Grid

structure Law (X : Type*) [Fintype X] where
  p : X → ℝ
  nn : ∀ x, 0 ≤ p x
  unit : ∑ x, p x = 1

namespace Law
variable {X Y I : Type*} [Fintype X] [Fintype Y] (μ : Law X)

def avg (f : X → ℝ) := ∑ x, μ.p x * f x

@[simp] theorem const (a : ℝ) : μ.avg (fun _ => a) = a := by
  rw [avg,← sum_mul,μ.unit,one_mul]

theorem mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : μ.avg f ≤ μ.avg g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nn x)

theorem nonneg {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ μ.avg f :=
  sum_nonneg fun x _ => mul_nonneg (μ.nn x) (h x)

theorem add (f g : X → ℝ) :
    μ.avg (fun x => f x + g x) = μ.avg f + μ.avg g := by
  simp [avg,mul_add,sum_add_distrib]
theorem sub (f g : X → ℝ) :
    μ.avg (fun x => f x - g x) = μ.avg f - μ.avg g := by
  simp [avg,mul_sub,sum_sub_distrib]
theorem mul (c : ℝ) (f : X → ℝ) :
    μ.avg (fun x => c * f x) = c * μ.avg f := by
  simp [avg,mul_sum,mul_left_comm]
theorem mul' (f : X → ℝ) (c : ℝ) :
    μ.avg (fun x => f x * c) = μ.avg f * c := by
  simp [avg,sum_mul,mul_assoc]
theorem sum (s : Finset I) (f : X → I → ℝ) :
    μ.avg (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, μ.avg (fun x => f x i) := by
  unfold avg
  simp_rw [mul_sum]
  rw [sum_comm]

theorem commute (ν : Law Y) (f : X → Y → ℝ) :
    μ.avg (fun x => ν.avg (f x)) = ν.avg (fun y => μ.avg (fun x => f x y)) := by
  unfold avg
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem cs (r f g : X → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (h : ∀ x, (r x)^2 ≤ f x * g x) : μ.avg r ^ 2 ≤ μ.avg f * μ.avg g := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun x _ => mul_nonneg (μ.nn _) (hf _)
  · exact fun x _ => mul_nonneg (μ.nn _) (hg _)
  · intro x _
    rw [mul_pow,mul_mul_mul_comm (μ.p x) (f x),← sq]
    exact mul_le_mul_of_nonneg_left (h x) (sq_nonneg _)

theorem sq_avg (f : X → ℝ) : μ.avg f ^ 2 ≤ μ.avg (fun x => (f x)^2) := by
  simpa using μ.cs f (fun x => (f x)^2) (fun _ => 1)
    (fun _ => sq_nonneg _) (fun _ => zero_le_one) (fun _ => (mul_one _).symm.le)

def joint (q : X → Law Y) : Law (X × Y) where
  p z := μ.p z.1 * (q z.1).p z.2
  nn z := mul_nonneg (μ.nn _) ((q _).nn _)
  unit := by simp [Fintype.sum_prod_type, ← mul_sum, Law.unit]

theorem joint_avg (q : X → Law Y) (f : X × Y → ℝ) :
    (μ.joint q).avg f = μ.avg (fun x => (q x).avg (fun y => f (x,y))) := by
  simp only [avg,joint,Fintype.sum_prod_type,mul_sum,mul_assoc]

def pair (ν : Law Y) := μ.joint (fun _ => ν)
theorem pair_avg (ν : Law Y) (f : X × Y → ℝ) :
    (μ.pair ν).avg f = μ.avg (fun x => ν.avg (fun y => f (x,y))) := joint_avg _ _ _

end Law
end Barrier
