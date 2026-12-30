import Barrier.Law

noncomputable section
namespace Barrier
open Finset

structure Base (X : Type) [Fintype X] where
  law : Law X
  pos : ∀ x, 0 < law.p x

namespace Base
variable {X : Type} [Fintype X] (p : Base X) (P : X → ℕ)

def mass (i : ℕ) := ∑ x, if P x = i then p.law.p x else 0

theorem mass_pos (x : X) : 0 < p.mass P (P x) := by
  unfold mass
  refine sum_pos' (fun y _ => ?_) ⟨x,mem_univ _,?_⟩
  · split
    · exact p.law.nn _
    · exact le_rfl
  · simpa using p.pos x

def part (x : X) : Law X where
  p y := (if P y = P x then p.law.p y else 0) / p.mass P (P x)
  nn y := div_nonneg (by split; exact p.law.nn _; exact le_rfl) (p.mass_pos _ _).le
  unit := by
    simp only [div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ (p.mass_pos _ _).ne'

theorem balance (x y : X) :
    p.law.p x * (p.part P x).p y = p.law.p y * (p.part P y).p x := by
  by_cases h : P y = P x
  · simp only [part,h,ite_true]; ring
  · simp [part,h,Ne.symm h]

theorem same {x y : X} (h : P x = P y) : p.part P x = p.part P y := by
  unfold part
  congr 1
  funext z
  simp [h]

def Meas (P : X → ℕ) (g : X → ℝ) := ∀ x y, P x = P y → g x = g y

theorem fix (f : X → ℝ) (hf : Meas P f) (x) : (p.part P x).avg f = f x := by
  conv_rhs => rw [← (p.part P x).const (f x)]
  apply sum_congr rfl
  intro y _
  by_cases h : P y = P x
  · simp [hf _ _ h]
  · simp [part,h]

theorem adjoint (f g : X → ℝ) :
    p.law.avg (fun x => (p.part P x).avg f * g x) =
      p.law.avg (fun y => f y * (p.part P y).avg g) := by
  simp only [Law.avg,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [← mul_assoc,← mul_assoc,p.balance P x y]
  ring

theorem project (f g : X → ℝ) (hg : Meas P g) :
    p.law.avg (fun x => (p.part P x).avg f * g x) =
      p.law.avg (fun x => f x * g x) := by
  rw [p.adjoint]
  simp_rw [p.fix P g hg]

theorem stable (f : X → ℝ) : p.law.avg (fun x => (p.part P x).avg f) = p.law.avg f := by
  simpa using p.project P f (fun _ => 1) (fun _ _ _ => rfl)

def Refines (P Q : X → ℕ) := ∀ x y, Q x = Q y → P x = P y

omit [Fintype X] in
theorem self_refines : Refines P P := fun _ _ => id

omit [Fintype X] in
theorem chain {P Q S : X → ℕ} (h : Refines P Q) (h' : Refines Q S) : Refines P S :=
  fun _ _ he => h _ _ (h' _ _ he)

end Base
end Barrier
