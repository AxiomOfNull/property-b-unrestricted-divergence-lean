import Barrier.PrescribedWindow

noncomputable section
namespace Barrier.Close
open Rows Factory Finset ErdosAsymptotic.Grid Real Restrict ShortCut Arena
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
    {S : Board V I} {q : Rates} {rows : Bool → Finset I} {c : Bool}
    {n k U T R t u w j s J l : ℕ} [NeZero (size n k)] {A η X B g : ℝ}

def capQ (n j : ℕ) := (n/2:ℝ)*exp (4*(j:ℝ))

theorem qfacts (hn : (0:ℝ) < n) (j : ℕ) (f : Bool) :
    0 < capQ n j ∧ (n:ℝ)/2 ≤ capQ n j*charge j f ∧
    log ((n:ℝ)/2 + capQ n j) - log ((n:ℝ)/2) + 2 ≤ 4*((j:ℝ)+1) := by
  have hx : 1 ≤ exp (4*(j:ℝ)) := one_le_exp_iff.mpr (by positivity)
  refine ⟨by unfold capQ;positivity,?_,?_⟩
  · unfold capQ charge concession
    rw [mul_assoc,mul_left_comm (exp _),← Real.exp_add]
    have hm : 1 ≤ exp (4*(j:ℝ)+(2-19/10*(laps j f:ℝ))) := by
      rw [one_le_exp_iff]
      cases f <;> simp [laps] <;> linarith [Nat.cast_nonneg (α:=ℝ) j]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  have he : (n:ℝ)/2 + capQ n j ≤ (n:ℝ)/2 * exp (4*(j:ℝ)+2) := by
    unfold capQ
    rw [Real.exp_add] 
    have h₂ : 2 ≤ exp 2 := by linarith [Real.add_one_le_exp 2]
    nlinarith only [mul_le_mul_of_nonneg_left hx hn.le,
      mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (n:ℝ)*exp (4*(j:ℝ)) by positivity)]
  have hl := Real.log_le_log (by unfold capQ;positivity) he
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp] at hl
  linarith

theorem scale_cost {H p r d L z : ℝ} (hn : 0 < d) (hc : 0 < H)
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hz : 0 ≤ z)
    (hl : L ≤ 4*((j:ℝ)+1)) :
    288*H*(wide j)^2*L*(r*(p*d^2*z/H)) ≤
      (288*(wide j)^2*(4*((j:ℝ)+1))*p*(z*r))*d^2 := by
  calc
    _ = (288*(wide j)^2*p*z*r*d^2)*L := by field_simp
    _ ≤ (288*(wide j)^2*p*z*r*d^2)*(4*((j:ℝ)+1)) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by ring

end Barrier.Close
