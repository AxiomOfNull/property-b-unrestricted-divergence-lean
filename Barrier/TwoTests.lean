import Barrier.PayJam

noncomputable section
namespace Barrier
open Rows Restrict Factory Real ShortCut Finset
open scoped Classical

/-- The only probability term here concerns the terminal
test and prescribed triples at levels above j. Z is an auxiliary endpoint. -/
def TwoTests : Prop :=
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
            pr (fun x => Deep.pending (game S (usual S q n g) h (line k U i) hsum J x) m j) +
              2*Deep.jamCost A n k U T m + 2*ShortCut.cost S n k U Z R J A g ≤ 1/8


theorem three_of_two_tests (h : TwoTests) : ThreeTests := by
  intro A hA
  obtain ⟨j,m,hm,h₀⟩ := h A hA
  refine ⟨j,m,hm,?_⟩
  intro η X B H hη he hx hb hB hH b hp
  obtain ⟨T,N,h₁⟩ := h₀ η X B H hη he hx hb hB hH b hp
  refine ⟨T,N,?_⟩
  intro n hn hn'
  obtain ⟨g,hg,hg',hv,h₂⟩ := h₁ n hn hn'
  refine ⟨g,hg,hg',hv,?_⟩
  intro V I _ _ _ q S hs
  obtain ⟨k,U,Z,J,inst,hf,hz,hz',hu,ht,hJ,hsmall,hgrid,hspan,hδ,hstrip,hw⟩ := h₂ q S hs
  refine ⟨k,U,Z,J,inst,hf,hz,hz',hu,ht,hJ,hsmall,hgrid,hspan,hδ,hstrip,?_⟩
  intro i hi hsum
  obtain ⟨hcap,htest⟩ := hw i hi hsum
  have hline := line_inside hf.fine hu (T:=T) (j:=j) (by omega) hi
  have hlow (c) : m*(100*k) ≤ line k U i c := by
    have hh := (hline c).1
    rw [Nat.mul_assoc] at hh;omega
  have hhigh (c) : line k U i c ≤ span k U T :=
    (Nat.le_add_right _ _).trans (hline c).2
  have hs' : 2*((U:ℝ)+T)*g ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (by gcongr) hg.le) hsmall
  exact ⟨hcap,(add_le_add (Deep.pay_jam S q hf hA hs hg hg' hs' hs.scale.speed
    (line k U i) hsum m J j hlow hhigh) le_rfl).trans htest⟩

theorem prepare_of_two_tests (h : TwoTests) : Preparation :=
  prepare_of_three_tests (three_of_two_tests h)

theorem of_two_tests (h : TwoTests) : Goal901 ∧ Goal629 :=
  of_preparation (prepare_of_two_tests h)

end Barrier
