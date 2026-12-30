module
public import Asymptotic.Uniform
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Data.Fintype.Prod

@[expose] public section
namespace ErdosAsymptotic.Grid

/-- Reveal the coordinates satisfying p, then average over the remaining coordinates. -/
theorem E_split {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    (p : ι → Prop) [DecidablePred p] (f : (ι → Ω) → ℝ) :
    E f = E (fun x : Subtype p → Ω => E (fun y : {i // ¬p i} → Ω =>
      f ((Equiv.piEquivPiSubtypeProd p (fun _ => Ω)).symm (x, y)))) := by
  let e := Equiv.piEquivPiSubtypeProd p (fun _ => Ω)
  unfold E
  rw [← Equiv.sum_comp e.symm f, Fintype.sum_prod_type, Fintype.card_congr e,
    Fintype.card_prod, Nat.cast_mul]
  simp only [div_eq_mul_inv, mul_inv_rev, ← Finset.sum_mul, e]
  ring

end ErdosAsymptotic.Grid