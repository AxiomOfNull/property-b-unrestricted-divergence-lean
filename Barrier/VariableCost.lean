import Barrier.Select

noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid Restrict Real Arena
open scoped Classical
variable {V I W : Type} [DecidableEq V] [Fintype V] [Fintype I] [Fintype W]

variable (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R j₀ lo hi : ℕ} [NeZero (size n k)]
    {A K α m g η X B p d ε : ℝ}

open Sign Plant Series

def variableCost (α : ℝ) := 2*(5/2*exp (25/2)+5/α)

theorem cost_nonneg (ha : 0 < α) : 0 ≤ variableCost α := by
  unfold variableCost;positivity

theorem speed_cap (hs : Pruned q S A n η X B g) : q.R ≤ 2/η := by
  have hp := q.positive.trans_le hs.scale.upper
  apply (le_div_iff₀ hp).2
  have hh := mul_le_mul_of_nonneg_right hs.scale.lower (zero_le_one.trans q.speed)
  rw [mul_comm]
  linarith only [hh,q.mean]

theorem varying_cap (hs : Pruned q S A n η X B g) (ha : 0 < α)
    (hx : 0 < X) (hb : 0 < B) (he : (exp (-α*X)+X/B)/η < ε) :
    q.R*(5/2*exp (25/2-α*X)+80*X/(16*α*B)) ≤ variableCost α*ε := by
  have hp := q.positive.trans_le hs.scale.upper
  let u : ℝ := 5/2*exp (25/2)
  let v := 5/α
  have h₁ : 0 ≤ u := by unfold u;positivity
  have h₂ : 0 ≤ v := by unfold v;positivity
  have heq : 5/2*exp (25/2-α*X)+80*X/(16*α*B) = u * exp (-α*X)+v*(X/B) := by
    rw [show 25/2-α*X = 25/2+ -α*X by ring,Real.exp_add]
    unfold u v
    field_simp
    <;> ring
  rw [heq]
  calc
    _ ≤ 2/η*((u+v)*(exp (-α*X)+X/B)) := by
      refine mul_le_mul (speed_cap S q hs) ?_ (by positivity) (by positivity)
      rw [add_mul,mul_add,mul_add]
      exact add_le_add (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
    _ = variableCost α*((exp (-α*X)+X/B)/η) := by unfold variableCost u v;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he.le (cost_nonneg ha)

end Barrier.Factory
