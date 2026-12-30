import Barrier.GrowingTail
import Barrier.TerminalSum

noncomputable section
namespace Barrier.Close
open Rows Factory Finset ErdosAsymptotic.Grid Real Restrict ShortCut Arena
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
    {S : Board V I} {q : Rates} {rows : Bool → Finset I} {c : Bool}
    {n k U T R t u w j s J l : ℕ} [NeZero (size n k)] {A η X B g : ℝ}

theorem summable_end (A : ℝ) : Summable (endCost A) := by
  refine ((ramp 3).mul_left (2*(2*(24*(2*A^2*exp 7*80200*145)*161)))).congr ?_
  intro j
  simp only [endCost,reach,endFee,savingEnd,sub_eq_add_neg,Real.exp_add,neg_div,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  ring

theorem choose_levels (A : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ l m : ℕ, 100 ≤ l ∧ 100 ≤ m ∧
      (∀ J, ∑ j ∈ Icc (l+1) J, tripleCost A j ≤ ε) ∧
      (∀ J, ∑ j ∈ Icc m J, endCost A j ≤ ε) ∧
      (∀ n k U T, Deep.jamCost A n k U T m ≤ Deep.zeroCost A n k U T + ε) := by
  obtain ⟨l,hl,hl'⟩ := triple_tail A he
  obtain ⟨m,hm⟩ := uniform_tail (summable_end A) (endCost_nn A) he
  obtain ⟨z,hz⟩ := Deep.depth_tail A he
  exact ⟨l,m+z+100,hl,by omega,hl',hm _ (by omega),hz _ (by omega)⟩

end Barrier.Close
