import Barrier.ClockHazard

noncomputable section
namespace Barrier.Rows
open Finset ErdosAsymptotic.Grid
open scoped Classical
variable {V R ι : Type} [Fintype V] [DecidableEq V] {D : ℕ} [NeZero D]
    (M : System V (Fin D) R) (F : Finset V)

open Triples Plant
variable {r b : V → ℕ} {n Q H e : ℝ} {L : ℕ} {hn : 0 < velocity r F}

def CoverRate (r : V → ℕ) (n e H m : ℝ) (c w : ℕ) :=
  (∀ i ∈ pairs M F, m+n/e ≤ velocity r (resid M F i)) ∧
  ∃ z β : ℝ, 0 < z ∧ z ≤ 1 ∧ 0 < β ∧
    (∀ v, pr (fun u => M.time v u ≤ w) ≤ β) ∧
    Real.exp ((1-z)*(2-m*((w-c:ℕ):ℝ)/D/β)) ≤ z*H

theorem low_plan {c w : ℕ} (ht : Band M b r L) (hc : c ≤ w) (hw : w ≤ L)
    {m : ℝ} (hh : CoverRate M F r n e H m c w) (Y : Finset V) :
    (contactPlan M F r hn n Q H e).qualified c w Y (pairs M F) m := by
  let p := contactPlan M F r hn n Q H e
  obtain ⟨htail,z,β,hz,hz',hb,hm,he⟩ := hh
  refine ⟨htail,fun Z hZ hS => ⟨z,hz,hz',le_trans ?_ he⟩⟩
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hz')
  apply sub_le_sub le_rfl
  have hD : (0:ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  change m ≤ ∑ v ∈ Z, (r v:ℝ) at hS
  refine le_trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hS (Nat.cast_nonneg (α:=ℝ) (w-c))) hD.le) hb.le) ?_
  simp only [div_eq_mul_inv,sum_mul,Triples.hits]
  refine sum_le_sum fun v hv => ?_
  have hp := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/100) (ht.margin hw v).1
  rw [conditional M p rfl ht hc hw (hZ hv),← div_eq_mul_inv,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) hp (hm v)

theorem basic_rate (ht : Band M b r L) {m : ℝ}
    (hr : ∀ i ∈ pairs M F, m+n/e ≤ velocity r (resid M F i)) (c w : ℕ) (hw : w ≤ L) :
    CoverRate M F r n e 1 m c w :=
  ⟨hr,1,99/100,one_pos,le_rfl,by norm_num,fun v => (ht.margin hw v).2,by simp⟩

end Barrier.Rows
