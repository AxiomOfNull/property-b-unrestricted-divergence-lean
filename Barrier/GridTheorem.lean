import Barrier.ProjectionLoss

noncomputable section
namespace Barrier.Plant
open Finset Product Real Series ErdosAsymptotic.Grid
open Frame

theorem choose_u {a K α δ : ℝ} (hK : 0 < K) (hd : 0 < δ) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ errorFactor a K α u ≤ δ := by
  let B := 128 * max 1 (radius a K α) * K
  have hb : 0 < B := by unfold B; positivity
  let u := min 1 (δ/B)
  have hu : 0 < u := by unfold u; positivity
  have h1 : u ≤ 1 := min_le_left _ _
  refine ⟨u,hu,h1,?_⟩
  have hh : u^2 ≤ δ/B := (pow_le_of_le_one hu.le h1 (by decide : 2 ≠ 0)).trans (min_le_right _ _)
  unfold errorFactor
  rw [mul_right_comm]
  exact (le_div_iff₀' hb).mp hh

def gain (u α : ℝ) := u^4*α/14
def discount (δ K u : ℝ) := 2*(1+Chosen.factor δ u*K)/u^4
def ceiling (δ K u : ℝ) := max K (Chosen.factor δ u^2*K)
def envelopeK (a K α δ u : ℝ) :=
  scaleFactor a (ceiling δ K u) (gain u α) (K/δ) (Chosen.factor δ u*K)

/-- A finite obstruction to (13), with the grid and the index sets all
quantified after the threshold. Only the center law needs pair control.
The anchor law and the upper cutoff for list lengths are derived. -/
theorem grid_obstruction {a K α δ b ε : ℝ} (ha : 0 < a) (hK : 0 < K) (hα : 0 < α)
    (hd : 0 < δ) (hb : 0 < b) (he : 0 < ε) :
    ∃ u η D B H : ℝ, ∃ k : ℕ, 0 < u ∧ u ≤ 1 ∧
      Scales (envelopeK a K α δ u) (gain u α) (discount δ K u)
        (priceBound a (ceiling δ K u)) b ε η D B H k ∧
      ∀ A₁ A₂ : ℝ, 0 < A₁ → ∃ N : ℝ, 0 < N ∧
      ∀ {V R Y C : Type} [Fintype V] [DecidableEq V] [Fintype R] [Fintype Y] [Fintype C]
        (g : Frame V R Y C) (E : R → Finset V) (Q : C → R → Prop) (n : ℝ),
        N ≤ n → g.Valid a K α n → g.Projected E Q a K α n η D H →
        Array.Admissible g.μ g.F n a K A₁ A₂ →
        ∑ y, g.ρ y * g.val y < 2*δ := by
  obtain ⟨u,hu,hu',hu''⟩ := choose_u (a:=a) (α:=α) hK hd
  have hf : 0 < Chosen.factor δ u := by unfold Chosen.factor; positivity
  have hc : 0 < gain u α := by unfold gain; positivity
  have ht : 0 < discount δ K u := by unfold discount; positivity
  have hk : 0 < ceiling δ K u := hK.trans_le (le_max_left _ _)
  obtain ⟨η,D,B,H,k,hs,h⟩ := list_obstruction ha hk hc (div_pos hK hd)
    (mul_pos hf hK) ht.le hb he
  refine ⟨u,η,D,B,H,k,hu,hu',hs,?_⟩
  intro A₁ A₂ hA₁
  obtain ⟨N,hN,hh⟩ := h A₁ A₂ hA₁
  refine ⟨max N (max (2/α) (1/u)),lt_max_of_lt_left hN,?_⟩
  intro V R Y C _ _ _ _ _ g E Q n hn hg hp had
  obtain ⟨hn,hM⟩ := max_le_iff.mp hn
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hM
  have hn₀ := hN.trans_le hn
  have hn' : 1 < α*n := lt_of_lt_of_le (by norm_num : (1:ℝ)<2) ((div_le_iff₀' hα).mp h₁)
  by_contra! h13
  have hm := hg.lower_mass ha hK hα hn₀ hn' hu hu' ((div_le_iff₀ hu).mp h₂) hu'' h13
  let hq : g.Chosen a K α n u δ := ⟨hg,hn₀,hn',hu,hu',hd,hm⟩
  have hw := hq.directed E hp.diff hp.regular
  have hη := hs.positive
  have hz := hq.missed_bound hp hη
  have hprice : (1+Chosen.factor δ u*K)*η = u^4*(discount δ K u*η)/2 := by
    unfold discount; field_simp
  rw [hprice] at hz
  obtain ⟨P,hg',hz'⟩ := Product.select hq.π hq.ν E g.μ g.F (fun y => g.P y.val)
    (pow_pos hu 4) (mul_pos hα hn₀) (mul_pos ht hη) (fun y => Chosen.value y)
    (hq.yield hp) hz
  have hk' : K ≤ ceiling δ K u := le_max_left _ _
  have hσ : Array.Sampled (g.μ.image g.F) n a (ceiling δ K u) A₁ A₂ :=
    ⟨C,_,g.μ,g.F,rfl,had.1,had.2.1.trans hk',had.2.2⟩
  have hx := hh hq.π hq.ν (fun _ => E) (g.μ.image g.F) P n g.distances hn hσ
    ((hq.anchored E hp.anchored).trans (le_max_right _ _))
    (hq.marg E hp.marginal) (fun _ => hp.size) hw
    (by rw [show 7*gain u α*n = u^4*(α*n)/2 by unfold gain; ring]; exact hg')
  have hH := zero_lt_one.trans_le hs.large
  exact hx.not_ge (hz'.trans (le_add_of_nonneg_right (by positivity)))

end Barrier.Plant
