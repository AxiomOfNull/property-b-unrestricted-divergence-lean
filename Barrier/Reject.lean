import Barrier.NoiseCost
import Barrier.ProtectedPrice
import Barrier.TwoSides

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


def omitCost (d : ℝ) := leakage (S.side q.z (!c)).w (S.side q.z c).w (relation S q rows c σ d) d

def rejectCost (d : ℝ) (i j : I) := noiseCost*(d*speedBill S q i j + omitCost S q rows c σ d i j)

theorem reject_nn (hd : 0 < d) (i j : I) : 0 ≤ rejectCost S q rows c σ d i j :=
  mul_nonneg noise_nn (add_nonneg (mul_nonneg hd.le (speed_nn _ _ _ _)) (leakage_nn _ _ _ _ _ _))

theorem rejected_price (hs : Pruned q S A n η X B g) (hd : 0 < d) :
    duo S q c (rejectCost S q rows c σ d) ≤ noiseCost*(164*d) := by
  unfold duo rejectCost
  rw [bill_scale,bill_add,bill_scale]
  apply mul_le_mul_of_nonneg_left _ noise_nn
  have hh := bill_leakage _ _ (relation S q rows c σ d) d
    (S.side q.z (!c)).nn (S.side q.z c).nn (hs.reduced.total_lt _).le (hs.reduced.total_lt _).le hd.le
  exact (add_le_add (mul_le_mul_of_nonneg_left (pay_speed S q c hs) hd.le) hh).trans
    (by linarith)

theorem leak_one {i j : I} (h : relation S q rows c σ d i j)
    (hn : ¬ approve S q rows c σ d i j) :
    ¬ S.mark i j ∧ 1 ≤ omitCost S q rows c σ d i j := by
  have h₀ : ¬ S.mark i j := fun hm => hn ⟨h,Or.inl hm⟩
  refine ⟨h₀,?_⟩
  let E := blockE S q rows c σ d
  let F := blockF S q rows c σ d
  change 1 ≤ bit (i ∉ F) * bit (relation S q rows c σ d i j) +
    bit (j ∉ E) * bit (relation S q rows c σ d i j) +
    bit (i ∈ F ∧ (∑ a ∈ F,(S.side q.z (!c)).w a) < d)
  rw [bit_pos h,mul_one,mul_one]
  by_cases hi : i ∈ F
  · rw [bit_neg (not_not.mpr hi),zero_add]
    by_cases hj : j ∈ E
    · have hh : part S q (!c) F < d := lt_of_not_ge (fun hd => hn ⟨h,Or.inr ⟨hi,hj,hd⟩⟩)
      unfold part at hh
      rw [show (∑ a : ↥F,(S.side q.z (!c)).w a) = ∑ a ∈ F,(S.side q.z (!c)).w a
        from sum_attach F _] at hh
      rw [bit_pos (And.intro hi hh)]
      exact le_add_of_nonneg_left (bit_nn _)
    rw [bit_pos hj];exact le_add_of_nonneg_right (bit_nn _)
  rw [bit_pos hi]
  exact (le_add_of_nonneg_right (bit_nn _)).trans (le_add_of_nonneg_right (bit_nn _))

end Barrier.Factory
