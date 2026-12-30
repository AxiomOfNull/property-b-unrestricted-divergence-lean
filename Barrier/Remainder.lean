import Barrier.ReadyGrid

noncomputable section
namespace Barrier
open Rows Restrict Factory Real ShortCut
open scoped Classical

/-- Unpaid probability after removing both the active short test
large blocked speed and nearby blocked pairs. This is a sufficient condition. -/
def UniformRemainder : Prop :=
  ∀ A : ℝ, 0 < A →
    ∃ (j m : ℕ) (d : ℝ), 100 ≤ m ∧ 0 < d ∧
    ∀ η X B H : ℝ, 0 < η → η < 1/4 → X = (1+log (1/η))^2 →
      1 ≤ X → B = X^2/η^2 → 1 ≤ H →
    ∀ b : ℕ, 0 < b →
    ∃ T N : ℕ, ∀ n ≥ N, 0 < n →
      ∃ g : ℝ, 0 < g ∧ g ≤ 1/2 ∧ 2*g*n ≤ n/H ∧
      ∀ {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] (q : Rates) (S : Board V I),
        Pruned q S A n η X B g → ReadyGrid S q n j T ⌈1/η⌉₊ m b g d

theorem cut_of_remainder (rest : UniformRemainder) : UniformCut := by
  intro A hA
  obtain ⟨j,m,d,hm,hd,h⟩ := rest A hA
  let l := 5*m
  have hl : 0 < l := by unfold l;omega
  obtain ⟨r,hr,hrd,hrb⟩ := small_multiple (baseCost A l) (by positivity : 0 < d/40)
  refine ⟨j,r,hr,?_⟩
  intro a ha har
  have hda : 20*a < d := by linarith
  have hbase : baseCost A l*a ≤ 1/32 :=
    (mul_le_mul_of_nonneg_left har (by unfold baseCost pairCost;positivity : 0 ≤ baseCost A l)).trans hrb
  obtain ⟨e,he,_,hev⟩ := small_multiple (coeff A d a l) zero_lt_one
  refine ⟨e,he,?_⟩
  intro η X B H hη hη' heq hx hB he' hH
  obtain ⟨b,hb,hw⟩ := width_exists ha hl A B
  obtain ⟨T,N,hN⟩ := h η X B H hη (hη'.trans_le (min_le_right _ _)) heq hx hB hH b hb
  refine ⟨T,max N ⌈2/a⌉₊,?_⟩
  intro n hn hp
  have hsize : 2 ≤ a*n := (div_le_iff₀' ha).mp ((Nat.le_ceil _).trans
    (Nat.cast_le.mpr ((le_max_right _ _).trans hn)))
  obtain ⟨g,hg,hg',hv,hu⟩ := hN n ((le_max_left _ _).trans hn) hp
  refine ⟨g,hg,hg',hv,?_⟩
  intro V I _ _ _ q S hs
  have hx' := zero_lt_one.trans_le hx
  exact balanced S q hs hA hg hg' ha hda hsize hm hb hw
    (cheap S q hs ha hd hx' (by rw [hB];positivity) he' hbase hev) (hu q S hs)

theorem prepare_of_remainder (h : UniformRemainder) : Preparation :=
  prepare_of_cut (cut_of_remainder h)

theorem of_remainder (h : UniformRemainder) : Goal901 ∧ Goal629 :=
  of_preparation (prepare_of_remainder h)

end Barrier
