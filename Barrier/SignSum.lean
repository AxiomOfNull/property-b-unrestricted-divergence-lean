import Barrier.TotalCharge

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

theorem sign_sum (hd : 0 < d) (hδ : 800*(radius n U T)^2*n ≤ 1) (lo : ℕ) :
    let M := run n k U R S (rows c) (span k U T) 0
    let Z := schedule S (100*k) lo hi (approve S q rows c σ d)
    let r := speed S.fresh R
    (∑ x ∈ family rows c j₀, (Z x).signBound M r (height j₀) ((n:ℝ)/2)
      (ordinaryW n j₀ (S.edge x.1) S.edge) σ (test S q c σ) (radius n U T)
      (fun y => (x.1,y.2))) ≤ coefficient A j₀ * (noiseCost*(164*d)) := by
  intro M Z r
  refine le_trans (total_charge S q rows c n j₀ A (rejectCost S q rows c σ d)
    (reject_nn S q rows c σ hd) (fun x => pairs ((Z x).rejected M) (Z x).F)
    (fun x y => (r y.1:ℝ)*(ordinaryW n j₀ (S.edge x.1) S.edge y *
      screenError σ (test S q c σ) (radius n U T) (x.1,y.2))) ?_)
      (mul_le_mul_of_nonneg_left (rejected_price S q rows c σ hs hd) (coefficient_nn _ _))
  intro x hx y hy
  obtain ⟨hm,hc⟩ := mem_filter.mp hy
  have he : S.edge y.2 ∩ S.edge x.1 = {y.1} := hc
  have hi' : x.1 ∈ rows (!c) := (mem_product.mp hx).1
  obtain ⟨hj,hn⟩ := (in_restrict M).mp (mem_product.mp hm).2
  exact ⟨he,single_charge S q c hs h.fits.pos hA (live _ _ hi') (live c _ hj) j₀
    (rejected_contact S q rows c σ hs hd hr hi' hj he hn hδ)⟩

end Barrier.Factory
