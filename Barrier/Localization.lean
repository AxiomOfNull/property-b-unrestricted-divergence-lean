import Barrier.Directed

noncomputable section
namespace Barrier.Product
open Finset Real Series ErdosAsymptotic.Grid

variable {V R Y : Type} [DecidableEq V] [Fintype R] [Fintype Y]
    {π₀ : Law Y} {ν : Y → Law R} {E : Y → R → Finset V}
    {n H C c : ℝ} {d : Y × R → R → ℝ}

theorem localization (h : Directed π₀ ν E d n H C) (hc : 0 < c) (hC : 0 < C)
    (hn : 0 < n) (hH : 0 < H) :
    ∃ bad : Y × R → Prop, prob (π₀.joint ν) bad ≤ c ∧
      anchorControl ν E bad n H (volumeCap C c) (areaCap C c) := by
  obtain ⟨bad,hb,hh⟩ := extract_caps h hc hC hn
  refine ⟨bad,hb,?_⟩
  intro z hz hm
  obtain ⟨h₁,h₂⟩ := hh z hm
  have hs : H*n ≤ size ν z.1 := by
    by_contra! h'
    apply hz
    exact fun i hi => (h.uniform _ i hi).trans (mul_le_mul_of_nonneg_right h'.le hi.le)
  refine ⟨(sum_le_sum (h.outside z)).trans h₁,?_⟩
  have hs' : squares ν d z ≤ squareCap C c * n^3/H := by
    rw [le_div_iff₀ hH]
    have hu := (mul_le_mul_of_nonneg_right hs
      (show 0 ≤ squares ν d z by unfold squares; positivity)).trans h₂
    apply le_of_mul_le_mul_left _ hn
    linarith only [hu]
  have hu : rectangle (ν z.1) (E z.1) (anchor E z) ≤
      squares ν d z + n/H*total ν d z := by
    rw [squares,total,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have hn' := le_trans (by positivity) (h.outside z i hi)
    refine (mul_le_mul (h.reverse z i hi) (h.outside z i hi)
      (by positivity) (by positivity)).trans_eq ?_
    ring
  refine hu.trans ((add_le_add hs' (mul_le_mul_of_nonneg_left h₁ (by positivity))).trans_eq ?_)
  unfold areaCap
  ring

def scaleFactor (a K c C D₀ : ℝ) :=
  lengthCap a K c (volumeCap C c) (areaCap C c) D₀

theorem small_error {a K H c A b ε η D F : ℝ} {k : ℕ}
    (hc : 0 < c) (hK : 0 < K) (hA : 0 ≤ A)
    {H₀ : ℝ} (hs : Scales H₀ c A (priceBound a K) b ε η D F H k) :
    A*η + c/(6*H*k) ≤ c := by
  have hk : (1:ℝ) ≤ k := by exact_mod_cast hs.many
  have hh : 0 < H := zero_lt_one.trans_le hs.large
  have hkp := hs.many
  have hη := hs.positive
  have h₁ : A*η ≤ A*k*η := by gcongr; exact le_mul_of_one_le_right hA hk
  have h₂ : c/(6*H*k) ≤ c/(2*H) := by
    apply div_le_div_of_nonneg_left hc.le (by positivity)
    nlinarith
  have h₃ := hs.gap 1 one_pos hs.large
  rw [div_one] at h₃
  exact (add_le_add h₁ h₂).trans ((add_le_add
    (le_add_of_nonneg_right (div_nonneg (priceBound_pos hK).le (sqrt_nonneg _))) le_rfl).trans h₃.le)

end Barrier.Product
