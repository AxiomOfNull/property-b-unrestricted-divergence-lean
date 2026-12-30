import Barrier.LocalSum
import Barrier.SignSum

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


variable (hs : Pruned q S A n η X B g) (hr : q.R = (R:ℝ)) (hA : 0 < A)
    (live : ∀ b, ∀ i ∈ rows b, S.live b i)
    (h : RangeData S rows n k U T R j₀ hi g)
include hs hr hA live h

def loadBound (q : Rates) (A α d X B : ℝ) (j₀ : ℕ) :=
  coefficient A j₀ * (q.R*(5/2*exp (25/2-α*X)+80*X/(16*α*B)) + rebate j₀ α*161) +
    (1/32 + coefficient A j₀ * (noiseCost*(164*d)))

theorem invoice_bound (hz : Full (pairBias S) σ z) (ha : 0 < α) (hd : 0 < d)
    (hδ : 800*(radius n U T)^2*n ≤ 1) (lo : ℕ) :
    (invoice S rows c (approve S q rows c σ d) h ha.le lo σ (test S q c σ)).total ≤
      loadBound q A α d X B j₀ := by
  exact add_le_add (local_sum S q rows c hs hr hA live h ha lo (approve S q rows c σ d))
    (add_le_add (clear_cost σ _ _ (S.side q.z (!c)).nn (S.side q.z c).nn
      (hs.reduced.total_lt _).le (hs.reduced.total_lt _).le (likelihood_nn S σ hz))
      (sign_sum S q rows c σ hs hr hA live h hd hδ lo))

end Barrier.Factory
