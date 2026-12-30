import Barrier.Reject

noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid Restrict Real Arena
open scoped Classical
variable {V I W : Type} [DecidableEq V] [Fintype V] [Fintype I] [Fintype W]

variable (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R j₀ lo hi : ℕ} [NeZero (size n k)]
    {A K α m g η X B p d ε : ℝ}

open Sign
variable (σ : Screen (I × I) W (kernel (pairBias S) univ)) {z : W → V → Bool}


theorem rejected_contact (hs : Pruned q S A n η X B g) (hd : 0 < d) (hr : q.R = (R:ℝ))
    {i j : I} {v : V} (hi : i ∈ rows (!c)) (hj : j ∈ rows c)
    (hc : S.edge j ∩ S.edge i = {v}) (hn : ¬ approve S q rows c σ d i j)
    {δ : ℝ} (hδ : 800*δ^2*n ≤ 1) :
    (speed S.fresh R v:ℝ)*screenError σ (test S q c σ) δ (i,j) ≤ rejectCost S q rows c σ d i j := by
  have nn := speed_nn S q i j
  have hw := speed_contact S q hr hc
  unfold rejectCost
  by_cases hh : d^2 ≤ prob (σ.p (i,j)) (test S q c σ)
  · have hp : relation S q rows c σ d i j := ⟨hi,hj,by rw [hc,card_singleton],hh⟩
    obtain ⟨h₀,h₁⟩ := leak_one S q rows c σ hp hn
    have he : speedBill S q i j = 1 := by simp [speedBill,bit_neg h₀]
    have hu : prob (σ.p (i,j)) (test S q c σ) ≤ 1^2 := by
      refine ((σ.p (i,j)).mono (g:=fun _ => 1) (fun _ => by unfold bit;split <;> norm_num)).trans ?_
      simp
    refine le_trans (mul_le_mul (hw.trans_eq he) (noise_bound S q σ hs hδ _ _ zero_le_one hu)
      (sqrt_nonneg _) zero_le_one) ?_
    rw [one_mul,mul_one]
    exact le_mul_of_one_le_right noise_nn (h₁.trans (le_add_of_nonneg_left (mul_nonneg hd.le nn)))
  refine le_trans (mul_le_mul hw (noise_bound S q σ hs hδ _ _ hd.le (le_of_not_ge hh))
    (sqrt_nonneg _) nn) ?_
  rw [mul_comm (speedBill S q i j),mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (leakage_nn _ _ _ _ _ _)) noise_nn

theorem protected_sum (hs : S.Sound q.n) (hr : q.R = (R:ℝ)) (i : I) :
    (∑ v ∈ S.edge i \ S.fresh, (speed S.fresh R v:ℝ)) = q.R*(S.one i+S.two i) := by
  rw [hs.count,hr,mul_comm]
  exact (sum_congr rfl fun v hv => show (speed S.fresh R v:ℝ) = R by
    rw [speed,ite_eq_right (mem_sdiff.mp hv).2]).trans (by rw [sum_const,nsmul_eq_mul])

theorem local_contact (hs : Pruned q S A n η X B g) (ha : 0 ≤ α)
    (hr : q.R = (R:ℝ)) {i j : I} {v : V} (hc : S.edge j ∩ S.edge i = {v}) :
    (speed S.fresh R v:ℝ) *
      (if 4*(4*α)*n < ∑ w ∈ S.edge i \ S.fresh,(speed S.fresh R w:ℝ) then 1 else rebate j₀ α)
      ≤ localCharge S q n α j₀ i j := by
  rw [protected_sum S q hs.reduced.sound hr]
  have hb : 0 ≤ rebate j₀ α := by unfold rebate wide;positivity
  unfold localCharge
  split
  next h =>
    have he : heavyRow S q n α i := by unfold heavyRow;linarith
    rw [bit_pos he,mul_one,mul_one]
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg hb (speed_nn _ _ _ _))
    have hv : 0 < R := by exact_mod_cast (show (0:ℝ) < R by rw [← hr];exact zero_lt_one.trans_le q.speed)
    rw [hr]
    exact Nat.cast_le.mpr (speed_le _ hv v)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (speed_contact S q hr hc) hb).trans
    (le_add_of_nonneg_left (mul_nonneg (zero_le_one.trans q.speed) (bit_nn _)))

end Barrier.Factory
