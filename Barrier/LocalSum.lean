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

theorem local_sum (ha : 0 < α) (lo : ℕ) (allow : I → I → Prop) :
    let M := run n k U R S (rows c) (span k U T) 0
    let Z := schedule S (100*k) lo hi allow
    let r := speed S.fresh R
    (∑ x ∈ family rows c j₀, (Z x).localBound M r α n (height j₀) ((n:ℝ)/2)
      (lightW M (Z x) r α j₀)) ≤ coefficient A j₀ *
        (q.R*(5/2*exp (25/2-α*X)+80*X/(16*α*B)) + rebate j₀ α*161) := by
  intro M Z r
  refine le_trans (total_charge S q rows c n j₀ A (localCharge S q n α j₀)
    (local_nn S q ha.le) (fun x => pairs ((Z x).localSystem M r α n) (Z x).F)
    (fun x y => (r y.1:ℝ)*lightW M (Z x) r α j₀ y) ?_)
      (mul_le_mul_of_nonneg_left (heavy_price S q c hs ha) (coefficient_nn _ _))
  intro x hx y hy
  have hy' : y ∈ pairs M (Z x).F := by
    unfold Stage.localSystem at hy
    split at hy
    · exact hy
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
    obtain ⟨h₃,h₄⟩ := mem_product.mp h₁
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h₃,((in_restrict M).mp h₄).1⟩,h₂⟩
  obtain ⟨hm,hc⟩ := mem_filter.mp hy'
  have he : S.edge y.2 ∩ S.edge x.1 = {y.1} := hc
  have h₁ := live (!c) x.1 (mem_product.mp hx).1
  have h₂ := live c y.2 (mem_product.mp hm).2
  exact ⟨he,single_charge S q c hs h.fits.pos hA h₁ h₂ j₀
    (local_contact S q hs ha.le hr (j₀:=j₀) he)⟩

end Barrier.Factory
