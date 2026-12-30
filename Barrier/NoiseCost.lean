import Barrier.BlocksV
import Barrier.WeightedBill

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


def noiseCost := sqrt (2*exp 1)

theorem noise_nn : 0 ≤ noiseCost := sqrt_nonneg _

theorem support_cost (hs : Pruned q S A n η X B g) (i j : I) :
    ∑ v, (pairBias S (i,j) v)^2 ≤ 2*n := by
  have hsize (i : I) : ((S.edge i).card:ℝ) ≤ n := hs.scale.size ▸ hs.reduced.sound.size i
  calc
    _ ≤ ∑ v, (bit (v ∈ S.edge i) + bit (v ∈ S.edge j)) := by
      refine sum_le_sum fun v _ => ?_
      unfold pairBias biasPair Sign.tilt
      by_cases ha : v ∈ S.edge i <;> by_cases hb : v ∈ S.edge j <;>
        by_cases hc : v ∈ S.fresh <;> norm_num [bit,ha,hb,hc]
    _ = ((S.edge i).card:ℝ)+(S.edge j).card := by
      rw [sum_add_distrib]
      rw [Array.sum_member,Array.sum_member]
    _ ≤ _ := by linarith only [hsize i,hsize j]

theorem noise_bound (hs : Pruned q S A n η X B g) {δ : ℝ} (hδ : 800*δ^2*n ≤ 1)
    (i j : I) {P : W → Prop} {b : ℝ} (hb : 0 ≤ b)
    (h : prob (σ.p (i,j)) P ≤ b^2) :
    screenError σ P δ (i,j) ≤ noiseCost*b := by
  have he := mul_le_mul_of_nonneg_left (support_cost S q hs i j)
    (by positivity : 0 ≤ 400*δ^2)
  have ht := exp_le_exp.mpr (show 400*δ^2*∑ v, (pairBias S (i,j) v)^2 ≤ 1 by linarith)
  rw [screenError,noiseCost,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,sq_sqrt (by positivity)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) h
    ((σ.p (i,j)).nonneg fun _ => bit_nn _) (by positivity)

end Barrier.Factory
