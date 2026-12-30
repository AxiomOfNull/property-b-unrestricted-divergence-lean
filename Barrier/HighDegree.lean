import Barrier.Neighborhood
import Barrier.Prior

noncomputable section
namespace Barrier.Sign
open Finset ErdosAsymptotic.Grid Real
variable {R C V : Type} [Fintype R] [Fintype C] [Fintype V] [DecidableEq V]
    (w : R → ℝ) (q : C → ℝ) (P : R → C → Prop) (E : R → Finset V)

def side (d : ℝ) := univ.filter fun i => d ≤ degree q P i

theorem missed_side (hw : ∀ i, 0 ≤ w i) {d : ℝ} (hd : 0 ≤ d) :
    ∑ i, w i * bit (i ∉ side q P d) * degree q P i ≤ d * ∑ i, w i := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : d ≤ degree q P i
  · have h : i ∈ side q P d := by simp [side,hi]
    simp only [bit_neg (not_not.mpr h),mul_zero,zero_mul]
    exact mul_nonneg (by assumption) (hw i)
  have h : i ∉ side q P d := by simp [side,hi]
  rw [bit_pos h,mul_one,mul_comm d]
  exact mul_le_mul_of_nonneg_left (le_of_not_ge hi) (hw i)

theorem high_degree (hw : ∀ i, 0 ≤ w i) (hq : ∀ c, 0 ≤ q c)
    {d : ℝ} (hd : 0 < d) :
    d^2 * Plant.Frame.Chosen.energy (side q P d) w E (log 1.1) ≤
       (∑ c, q c) * inc w q P (gain E) := by
  have hn (i) : 0 ≤ w i * degree q P i :=
    mul_nonneg (hw _) (sum_nonneg fun c _ => mul_nonneg (hq _) (bit_nn _))
  have hg (i j) : 0 ≤ gain E i j := by unfold gain; positivity
  have hsub (i) : 0 ≤ ∑ j, w j * degree q P j * gain E i j :=
    sum_nonneg fun j _ => mul_nonneg (hn _) (hg _ _)
  refine le_trans ?_ (combine w q P E hq)
  unfold Screen.score
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (side q P d))
    (fun i _ _ => mul_nonneg (hn _) (hsub _)))
  rw [Plant.Frame.Chosen.energy,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' := (mem_filter.mp hi).2
  rw [mul_sum,mul_sum,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (side q P d))
    (fun j _ _ => mul_nonneg (hn i) (mul_nonneg (hn _) (hg i _))))
  refine sum_le_sum fun j hj => ?_
  have he : exp (log 1.1 * Array.common E (i,j)) = gain E i j := by
    rw [Array.common,mul_comm,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<1.1)];rfl
  rw [he]
  calc
    _ = w i * d * (w j * d * gain E i j) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hi' (hw _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mem_filter.mp hj).2 (hw _))
      (hg i j)) (mul_nonneg (mul_nonneg (hw _) hd.le) (hg i j)) (hn i)

end Barrier.Sign
