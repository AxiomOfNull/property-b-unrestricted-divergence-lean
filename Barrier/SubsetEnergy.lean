import Barrier.Financing

noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid Restrict Real Arena
open scoped Classical
variable {V I W : Type} [DecidableEq V] [Fintype V] [Fintype I] [Fintype W]

variable (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R j₀ lo hi : ℕ} [NeZero (size n k)]
    {A K α m g η X B p d ε : ℝ}

open Plant Series
def freshSet (i : I) := S.edge i ∩ S.fresh

theorem subtype_energy (J : Finset I) (w : I → ℝ) (a b : ℝ) :
    Plant.Frame.Chosen.energy univ (fun i : ↥J => b*w i) (projected S J) a =
      b^2 * Plant.Frame.Chosen.energy J w (freshSet S) a := by
  let f (i j : I) := w i*w j*exp (a*Array.common (freshSet S) (i,j))
  have hs : (∑ i : ↥J, ∑ j : ↥J, f i j) = ∑ i ∈ J, ∑ j ∈ J, f i j := by
    calc
      _ = ∑ i : ↥J, ∑ j ∈ J, f i j := sum_congr rfl fun i _ => sum_attach J (f i)
      _ = _ := sum_attach J (fun i => ∑ j ∈ J, f i j)
  rw [Plant.Frame.Chosen.energy,Plant.Frame.Chosen.energy]
  trans b^2 * (∑ i : ↥J, ∑ j : ↥J, f i j)
  · simp only [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold f projected freshSet Array.common;ring
  rw [hs]
  simp only [f,mul_sum,mul_assoc]

theorem normalized_energy (J : Finset I) (a : ℝ) (hp : 0 < part S q c J)
    (hm : 0 < m) (hl : m ≤ part S q c J) (hb : 0 ≤ B)
    (he : Plant.Frame.Chosen.energy J (S.side q.z c).w (freshSet S) a ≤ B) :
    SelfBound (law S q c J hp) (projected S J) a (m⁻¹^2*B) := by
  have hh := subtype_energy S J (S.side q.z c).w a (part S q c J)⁻¹
  refine le_trans (le_of_eq ?_) (hh.le.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _)
    |>.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (show (part S q c J)⁻¹ ≤ m⁻¹ by simpa only [one_div] using one_div_le_one_div_of_le hm hl) 2) hb)))
  rw [Law.pair_avg,Plant.Frame.Chosen.energy]
  simp only [law,Law.avg,div_eq_mul_inv,mul_comm (part S q c J)⁻¹]

end Barrier.Factory
