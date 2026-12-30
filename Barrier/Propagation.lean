import Barrier.Series
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace Barrier.Series
open Finset

variable {V Y : Type} [DecidableEq V] [Fintype V] [Fintype Y]
    (σ τ : Trial Y V)

def Close (t ε : ℝ) (m : ℕ) := ∀ k ≤ m, ∀ (f : Weight Y V) (B : ℝ),
  0 ≤ B → bounded f B → |coeff σ k t f - coeff τ k t f| ≤ B*ε
def Growth (σ : Trial Y V) (K R : ℝ) (m : ℕ) := ∀ k ≤ m, moment σ k ≤ K*R^k

omit [DecidableEq V] in
theorem truncation {t h ε B : ℝ} {k m : ℕ} (d : ℕ) (hh : 0 ≤ h) (hu : h ≤ 1)
    (he : 0 ≤ ε) (hk : k ≤ m)
    (f : Weight Y V) (hB : 0 ≤ B) (hf : bounded f B) (hc : Close σ τ t ε (m+d)) :
    |(∑ j ∈ range d, (-h)^j * coeff σ (k+j) t (lift k j f)) -
      ∑ j ∈ range d, (-h)^j * coeff τ (k+j) t (lift k j f)| ≤
      (d:ℝ)*(2^(m+d)*B*ε) := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have ht (j) (hj : j ∈ range d) :
      |(-h)^j*coeff σ (k+j) t (lift k j f) - (-h)^j*coeff τ (k+j) t (lift k j f)| ≤
      2^(m+d)*B*ε := by
    have hkj : k+j ≤ m+d := Nat.add_le_add hk (mem_range.mp hj).le
    rw [← mul_sub,abs_mul,abs_pow,abs_neg,abs_of_nonneg hh]
    refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hh hu)).trans ?_
    refine (hc _ hkj _ _ (by positivity) (boundLift k f j hB hf)).trans ?_
    gcongr; norm_num
  simpa using sum_le_card_nsmul (range d) _ _ ht

theorem shift {t h ε B K R : ℝ} {k m : ℕ} (d : ℕ) (hh : 0 ≤ h) (ht : h ≤ t) (hu : t ≤ 1)
    (he : 0 ≤ ε) (hk : k ≤ m) (hK : 0 ≤ K) (hR : 1 ≤ R)
    (f : Weight Y V) (hB : 0 ≤ B) (hf : bounded f B)
    (hc : Close σ τ t ε (m+d)) (h₁ : Growth σ K R (m+d)) (h₂ : Growth τ K R (m+d)) :
    |coeff σ k (t-h) f - coeff τ k (t-h) f| ≤
      B * (2*K*(2*R)^m * (2*R*h)^d + d*2^(m+d)*ε) := by
  let A (π₀ : Trial Y V) := ∑ j ∈ range d, (-h)^j * coeff π₀ (k+j) t (lift k j f)
  have ha (π₀ : Trial Y V) (hπ : Growth π₀ K R (m+d)) :
      |coeff π₀ k (t-h) f - A π₀| ≤ B*K*(2*R)^m*(2*R*h)^d := by
    refine (remainder π₀ k t h f d hh ht hu hB hf).trans ?_
    have h₀ : 0 ≤ R := by linarith
    refine (mul_le_mul_of_nonneg_left (hπ (k+d) (by omega)) (by positivity)).trans ?_
    calc
      _ = B*K*(2*R)^k*(2*R*h)^d := by rw [pow_add,pow_add]; simp only [mul_pow]; ring
      _ ≤ _ := by have h₃ : 1 ≤ 2*R := by linarith
                  gcongr
  have h₃ : |A σ - A τ| ≤ _ := truncation σ τ d hh (ht.trans hu) he hk f hB hf hc
  refine (abs_sub_le (coeff σ k (t-h) f) (A σ) (coeff τ k (t-h) f)).trans ?_
  have h₄ := abs_sub_le (A σ) (A τ) (coeff τ k (t-h) f)
  rw [abs_sub_comm (A τ)] at h₄
  linarith only [ha σ h₁,ha τ h₂,h₃,h₄]

theorem step_size {K R h ε : ℝ} (hK : 0 < K) (hR : 1 ≤ R) (he : 0 < ε)
    (_hh : 0 ≤ h) (hs : 2*R*h ≤ 1/2) (m : ℕ) :
    ∃ (d : ℕ) (δ : ℝ), 0 < δ ∧
      2*K*(2*R)^m * (2*R*h)^d + d*2^(m+d)*δ ≤ ε := by
  have hR' : 0 < R := by linarith
  obtain ⟨d,hd⟩ := exists_pow_lt_of_lt_one (show 0 < (ε/2)/(2*K*(2*R)^m) by positivity)
    (show 2*R*h < 1 by linarith)
  rw [lt_div_iff₀ (by positivity)] at hd
  let x := (d:ℝ)*2^(m+d)
  refine ⟨d,(ε/2)/(x+1),by unfold x; positivity,?_⟩
  have hu : x*((ε/2)/(x+1)) ≤ ε/2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by unfold x; positivity)]
    linarith
  unfold x at hu
  linarith

end Barrier.Series
