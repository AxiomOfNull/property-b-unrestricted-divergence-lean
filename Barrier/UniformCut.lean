import Barrier.Balanced

noncomputable section
namespace Barrier
open Rows Restrict Factory Real
open scoped Classical

def UniformCut : Prop :=
  ∀ A : ℝ, 0 < A → ∃ (j₀ : ℕ) (r : ℝ), 0 < r ∧
  ∀ α : ℝ, 0 < α → α ≤ r → ∃ e : ℝ, 0 < e ∧
  ∀ η X B H : ℝ, 0 < η → η < min e (1/4) → X = (1+log (1/η))^2 →
    1 ≤ X → B = X^2/η^2 → (exp (-α*X)+X/B)/η < e → 1 ≤ H →
  ∃ T N : ℕ, ∀ n ≥ N, 0 < n →
    ∃ g : ℝ, 0 < g ∧ g ≤ 1/2 ∧ 2*g*n ≤ n/H ∧
    ∀ {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] (q : Rates) (S : Board V I),
      Pruned q S A n η X B g → Balanced S q n j₀ T ⌈1/η⌉₊ g

theorem prepare_of_cut (cut : UniformCut) : Preparation := by
  intro C hC
  let A := 40*C
  have hA : 0 < A := by unfold A;positivity
  obtain ⟨j,r,hr,h⟩ := cut A hA
  obtain ⟨α,hα,hs,hreb⟩ := small_multiple (coefficient A j*192*wide j*161) hr
  obtain ⟨d,hd,_,hnoise⟩ := small_multiple (coefficient A j*noiseCost*164) zero_lt_one
  obtain ⟨K,hK,hk⟩ := enough_exists hd A j
  obtain ⟨e,he,hc⟩ := h α hα hs
  obtain ⟨ε,hε,hle,hvar⟩ := small_multiple (coefficient A j*variableCost α) he
  refine ⟨A,log 1.1,K,α,1/16,α,ε,d,le_rfl,Real.log_pos (by norm_num),hK,hα,
    by norm_num,hα,hε,hd,?_⟩
  intro u η X B H k hw
  have sw := hw.2.2
  obtain ⟨T,N,hN⟩ := hc η X B H sw.positive (sw.small.trans_le (min_le_min_right _ hle))
    sw.point sw.big sw.pair (sw.rare.trans_le hle) sw.large
  refine ⟨max N ⌈rowThreshold A η α (1/16) T⌉₊,?_⟩
  intro n hn hp
  obtain ⟨g,hg,hg',hv,hu⟩ := hN n ((le_max_left _ _).trans hn) hp
  refine ⟨g,hg,by linarith only [hg'],?_⟩
  intro V I _ _ _ q S hq
  have hx : 0 < X := zero_lt_one.trans_le sw.big
  have hb : 0 < B := by rw [sw.pair];have := sw.positive;positivity
  exact prepare_balanced S q hq hq.scale.speed hA hg hg' hv hα (by norm_num : (0:ℝ) < 1/16)
    hd hk (budget S q hq hα hx hb sw.rare hvar hreb hnoise)
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))) (hu q S hq)

theorem of_uniform_cut (cut : UniformCut) : Goal901 ∧ Goal629 :=
  of_preparation (prepare_of_cut cut)

end Barrier
