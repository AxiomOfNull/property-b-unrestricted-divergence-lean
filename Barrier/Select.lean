import Barrier.SelectMass

noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid Restrict Real Arena
open scoped Classical
variable {V I W : Type} [DecidableEq V] [Fintype V] [Fintype I] [Fintype W]

variable (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R j₀ lo hi : ℕ} [NeZero (size n k)]
    {A K α m g η X B p d ε : ℝ}

open Sign Plant Series

structure Enough (A K d : ℝ) (j₀ : ℕ) : Prop where
  prior : scaleCost A (j₀+1)^2*energyCap (d^2) d ≤ K
  centre : d⁻¹^2*energyCap (d^2) d ≤ K
  time : scaleCost A (j₀+1)*160 ≤ K*d
  row : scaleCost A (j₀+1) ≤ K

theorem select (hs : Pruned q S A n η X B g) (hr : q.R = (R:ℝ)) (hA : 0 < A)
    (live : ∀ b, ∀ i ∈ rows b, S.live b i)
    (h : RangeData S rows n k U T R j₀ hi g)
    (ha : 0 < α) (hp : 0 < p) (hd : 0 < d)
    (hδ : 800*(radius n U T)^2*n ≤ 1) (lo : ℕ)
    (hk : Enough A K d j₀) (hb : loadBound q A α d X B j₀ + p ≤ 1/4) :
    ∃ allow : I → I → Prop, 1/4 ≤ pr (active S rows c n k U T R lo hi j₀ allow) →
      Funded S q rows n k U T R lo hi j₀ c A (log 1.1) K α p d g allow := by
  obtain ⟨W,inst,σ,z,hz⟩ := common_signs S
  let E := blockE S q rows c σ d
  let F := blockF S q rows c σ d
  let P := test S q c σ
  let allow := approve S q rows c σ d
  let D := invoice S rows c allow h ha.le lo σ P
  have ht : D.total+p ≤ 1/4 := le_trans (add_le_add_left
    (invoice_bound S q rows c σ hs hr hA live h hz ha hd hδ lo) _) hb
  refine ⟨allow,fun hf => ?_⟩
  have hm := sufficient_mass S q rows c σ h ha hp hz ht hf
  obtain ⟨hF,hE⟩ := block_live S q rows c σ hd
  obtain ⟨h₁,h₂⟩ := rectangles S q rows c σ hs hz hd
  refine ⟨E,F,I × I,W,inst,pairBias S,σ,z,P,D,hd.trans_le hm,
    fun i hi => live c i (hE hi),fun i hi => live (!c) i (hF hi),
    fun i hi => h.width c i (hE hi),fun i hi => h.width (!c) i (hF hi),hm,?_,?_,hz,?_,ht⟩
  · exact (subtype_energy S E (S.side q.z c).w (log 1.1) (scaleCost A (j₀+1))).le.trans
      ((mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans hk.prior)
  · exact le_trans (normalized_energy S q (!c) F (log 1.1) (hd.trans_le hm)
      hd hm (by unfold energyCap;positivity) h₁) hk.centre
  intro x _ v hv j _ hu he
  have hx := approve_fresh S q rows c σ (i:=x.1) (j:=j) (v:=v) hv hu he
  exact ⟨hx.2.1,hx.1⟩

end Barrier.Factory
