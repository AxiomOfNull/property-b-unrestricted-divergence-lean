import Barrier.ResidueV

noncomputable section
namespace Barrier
open Rows Restrict Factory Real ShortCut Finset
open scoped Classical

/-- The only probability term here concerns deep blocking, the terminal
test and prescribed triples at levels above j. Z is an auxiliary endpoint. -/
def ThreeTests : Prop :=
  ∀ A : ℝ, 0 < A → ∃ (j m : ℕ), 100 ≤ m ∧
    ∀ η X B H : ℝ, 0 < η → η < 1/4 → X = (1+log (1/η))^2 →
      1 ≤ X → B = X^2/η^2 → 1 ≤ H →
    ∀ b : ℕ, 0 < b →
    ∃ T N : ℕ, ∀ n ≥ N, 0 < n →
      ∃ g : ℝ, 0 < g ∧ g ≤ 1/2 ∧ 2*g*n ≤ n/H ∧
      ∀ {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] (q : Rates) (S : Board V I),
        Pruned q S A n η X B g →
        let R := ⌈1/η⌉₊
        ∃ (k U Z J : ℕ) (_ : NeZero (size n k)) (h : Fits n k U T R),
          Fits n k U Z R ∧ T ≤ Z ∧ b+4*m < U ∧ b+(j+1)+m ≤ T ∧ 4*m ≤ J ∧
          2*((U:ℝ)+Z)*g ≤ 1 ∧ 2*(∑ v, speed S.fresh R v) ≤ k ∧
          |radius n U T| ≤ 1/200 ∧ 800*(radius n U T)^2*n ≤ 1 ∧
          3*strip n U Z R ≤ 1 ∧
          ∀ i < 100*k*b, ∀ hsum : line k U i true + line k U i false = 2*cut k U,
            (∀ c, line k U i c+J*(100*k)+2*J*(100*k) ≤ span k U Z) ∧
            pr (fun x => leftOver (game S (usual S q n g) h (line k U i) hsum J x) m j) +
              2*ShortCut.cost S n k U Z R J A g ≤ 1/8

theorem remainder_of_three_tests (h : ThreeTests) : UniformRemainder := by
  intro A hA
  obtain ⟨j,m,hm,h₀⟩ := h A hA
  refine ⟨j,m,1,hm,one_pos,?_⟩
  intro η X B H hη he hx hb hB hH b hp
  obtain ⟨T,N,h₁⟩ := h₀ η X B H hη he hx hb hB hH b hp
  refine ⟨T,N,?_⟩
  intro n hn hn'
  obtain ⟨g,hg,hg',hv,h₂⟩ := h₁ n hn hn'
  refine ⟨g,hg,hg',hv,?_⟩
  intro V I _ _ _ q S hs
  obtain ⟨k,U,Z,J,inst,hf,hz,hz',hu,ht,hJ,hsmall,hgrid,hspan,hδ,hstrip,hw⟩ := h₂ q S hs
  refine ⟨k,U,J,inst,hf,hu,ht,hJ,le_trans ?_ hsmall,hgrid,hspan,hδ,?_⟩
  · exact mul_le_mul_of_nonneg_right (by gcongr) hg.le
  intro i hi hsum
  obtain ⟨hcap,htest⟩ := hw i hi hsum
  exact (remainder_bound S q hf (line k U i) hsum hz hs hA hs.scale.speed hg.le hg'
    hsmall hstrip (by omega) hJ hcap 1 j).trans htest

theorem prepare_of_three_tests (h : ThreeTests) : Preparation :=
  prepare_of_remainder (remainder_of_three_tests h)

theorem of_three_tests (h : ThreeTests) : Goal901 ∧ Goal629 :=
  of_preparation (prepare_of_three_tests h)

end Barrier
