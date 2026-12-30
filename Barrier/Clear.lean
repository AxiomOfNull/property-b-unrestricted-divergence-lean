import Barrier.HighDegree
import Barrier.Financing
import Barrier.Sign12
noncomputable section
namespace Barrier.Sign
open Finset ErdosAsymptotic.Grid Real
open scoped Classical
variable {V I X : Type} [Fintype I] [Fintype V] [DecidableEq V] [Fintype X]

variable {G : I × I → I × I → ℝ} (s : Screen (I × I) X G) (w q : I → ℝ)

def clear (x : X) := (∑ i, ∑ j, w i*q j*s.L (i,j) x) ≤ 32

theorem clear_cost (hw : ∀ i, 0 ≤ w i) (hq : ∀ j, 0 ≤ q j)
    (ht : ∑ i, w i ≤ 1) (hu : ∑ j, q j ≤ 1) (hs : ∀ i x, 0 ≤ s.L i x) :
    s.μ.avg (fun x => bit (¬ clear s w q x)) ≤ 1/32 := by
  have hh (i : I × I) : s.μ.avg (s.L i) = 1 := by
    simp only [Law.avg,← s.density,(s.p i).unit]
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<32),← Law.mul']
  calc
    _ ≤ s.μ.avg (fun x => ∑ i, ∑ j, w i*q j*s.L (i,j) x) := by
      refine s.μ.mono fun x => ?_
      by_cases h : clear s w q x
      · rw [bit_neg (not_not.mpr h),zero_mul]
        exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
          mul_nonneg (mul_nonneg (hw i) (hq j)) (hs _ _)
      rw [bit_pos h,one_mul]
      exact le_of_not_ge h
    _ = (∑ i, w i)*(∑ j, q j) := by
      simp only [Law.sum,Law.mul,hh,mul_one,sum_mul,mul_sum]
      rw [sum_comm]
    _ ≤ 1 := (mul_le_of_le_one_right (sum_nonneg fun i _ => hw i) hu).trans ht

def swap : Screen (I × I) X (fun i j => G i.swap j.swap) where
  μ := s.μ
  p i := s.p i.swap
  T := s.T
  L i := s.L i.swap
  D i := s.D i.swap
  density i := s.density _
  output i := s.output _
  stationary := s.stationary
  gram i j := s.gram _ _
  compare i := s.compare _

theorem clear_swap (x : X) : clear (swap s) q w x ↔ clear s w q x := by
  unfold clear
  rw [sum_comm]
  simp only [swap,Prod.swap_prod_mk,mul_comm (q _) (w _)]

theorem clear_mass (hw : ∀ i, 0 ≤ w i) (hq : ∀ j, 0 ≤ q j) (hs : ∀ i x, 0 ≤ s.L i x)
    (P : I → I → Prop) (x : X) (hx : clear s w q x) :
    s.mass (edge w q P) x ≤ 32 := by
  rw [Screen.mass,Fintype.sum_prod_type]
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) hx
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (mul_nonneg (hw i) (hq j))
    (by unfold bit;split <;> norm_num)) (hs _ _)

end Barrier.Sign
