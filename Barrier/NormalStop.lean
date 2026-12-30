import Barrier.Drift
noncomputable section
namespace Barrier.Restrict
open Real Finset ErdosAsymptotic.Grid
variable {I X : Type} [Fintype I] {η b a : ℝ}

/-- A deterministic normal outcome in an arbitrarily adaptive finite
restriction. The positive and negative rows may evolve dependently.
a is the normalized point threshold. The common residual charge is
bounded for use with any nonnegative extra costs paid by the steps. -/
theorem normal_stop (g : X → Node I) (rank : X → ℕ) (done : X → Prop)
    (T : X → I → I → Prop) (he : 0 < η) (he' : η ≤ 1/2)
    (ha : 0 < a) (ha' : a ≤ 4*η)
    (hm : ∀ i, 0 ≤ rest η (g i) (T i))
    (next : ∀ i, ¬ done i → ∃ p l r z, rank p < rank i ∧ rank l < rank i ∧ rank r < rank i ∧
      Step η (a/(8*η)) z (g i) (g p) (g l) (g r))
    (i : X) (hx : (g i).extra ≤ 1/4)
    (hs : total (g i).pos + total (g i).neg ≤ 1/20)
    (hp : ∀ j, (g i).pos.marks j = 0) (hn : ∀ j, (g i).neg.marks j = 0) :
    ∃ j, done j ∧ total (g j).pos < 1 ∧ total (g j).neg < 1 ∧
      joint (g j) (T j) ≤ 160*η ∧ (g j).extra ≤ 5/2 ∧
      ∀ k, rare (g j).pos k ≤ 5/2*exp (25/2-a*k/(8*η)) ∧
        rare (g j).neg k ≤ 5/2*exp (25/2-a*k/(8*η)) := by
  let b := a/(8*η)
  have hb : 0 ≤ b := by unfold b; positivity
  have hb' : b ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < 8*η)).mpr (by linarith)
  have hi : score b (g i) 0 0 ≤ 5/2 := by
    have hh (s : Side I) (h : ∀ j, s.marks j = 0) : hedge b s 0 0 = 1+total s := by
      simp [hedge,premium,total,h]
    rw [score,fuel,neg_zero,hh _ hp,hh _ hn]
    unfold credit
    linarith only [hx,hs,sq_nonneg (total (g i).pos),sq_nonneg (total (g i).neg)]
  obtain ⟨j,hj,h₁,h₂,h₃,h₄⟩ := choose_terminal g rank done he he' hb hb' next i hi
  refine ⟨j,hj,h₁,h₂,?_,h₃,fun k => ?_⟩
  · have ht := sub_nonneg.mp (hm j)
    have hh := (div_le_iff₀ (by positivity : 0 < 64*η)).mp (ht.trans h₃)
    linarith
  · rw [show 25/2-a*k/(8*η) = 5*(5/2)-b*k by unfold b;ring]
    exact h₄ k

end Barrier.Restrict
