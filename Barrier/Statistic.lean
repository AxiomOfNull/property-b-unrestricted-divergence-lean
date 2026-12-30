import Barrier.Sampled
import Mathlib.Data.Nat.Choose.Cast

noncomputable section
namespace Barrier.Product
open Finset Real Series

variable {V Y R : Type} [Fintype V] [DecidableEq V] [Fintype R] [Fintype Y]
    (π₀ : Law Y) (ν : Y → Law R) (E : Y → R → Finset V)

def priceBound (a K : ℝ) := (K+1)*radius a + 2*((K+1)*radius a^2) + 1

theorem priceBound_pos {a K : ℝ} (hK : 0 < K) : 0 < priceBound a K := by
  have : 0 < radius a := lt_of_lt_of_le zero_lt_one (radius_pos a)
  unfold priceBound; positivity

theorem second_eq (τ : Law (Finset V)) :
    moment2 π₀ ν E τ =
      Series.moment (observation τ id (π₀.joint ν) (anchor E)) 1 +
      2 * Series.moment (observation τ id (π₀.joint ν) (anchor E)) 2 := by
  let σ := observation τ id (π₀.joint ν) (anchor E)
  have he (n : ℕ) : (n:ℝ)^2 = (n.choose 1:ℝ) + 2*(n.choose 2:ℝ) := by
    rw [Nat.choose_one_right,Nat.cast_choose_two]; ring
  have hh : moment2 π₀ ν E τ = σ.avg (fun z => (z.2.card:ℝ)^2) := by
    unfold σ moment2 second
    rw [observed,Law.joint_avg]
    congr 1
    funext y
    exact Law.commute τ (ν y) (fun s r => ((s ∩ E y r).card:ℝ)^2)
  rw [hh]
  simp_rw [he]
  rw [Law.add,Law.mul]
  rfl

theorem second_bound {a K : ℝ} (ha : 0 < a) (hK : 0 < K)
    (σ τ : Law (Finset V)) (hσ : SelfBound σ id a K)
    (hb : SelfBound (π₀.joint ν) (anchor E) a K)
    (h : ∀ i < 2, Array.error σ id τ (i+1) ≤ precision K (radius a) 1 2) :
    moment2 π₀ ν E τ + 1 ≤ priceBound a K := by
  have hu := accurate σ id τ (π₀.joint ν) (anchor E) hK ha zero_le_one hb 2 h
  have hg := growth_other _ _ (radius_pos a) le_rfl 2 hu
    (growth σ id (π₀.joint ν) (anchor E) hK ha hσ hb 2)
  rw [second_eq]
  have h₁ := hg 1 (by decide)
  rw [pow_one] at h₁
  exact add_le_add (add_le_add h₁ (mul_le_mul_of_nonneg_left (hg 2 le_rfl) (by norm_num))) le_rfl

omit [Fintype V] in
theorem weaken {X : Type} [Fintype X] (μ : Law X) (F : X → Finset V) {a K b : ℝ}
    (h : SelfBound μ F a K) (hb : b ≤ a) : SelfBound μ F b K := by
  exact (Law.mono _ (fun z => exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb
    (show 0 ≤ Array.common F z by unfold Array.common; positivity)))).trans h

/-- The global product-approximation and deletion conclusion of Section 10.
The leading constant depends only on the two exponential moment parameters,
even though the threshold may depend on the point and pair cutoffs. -/
theorem statistic_bound {a K A ε : ℝ} (B : ℝ) (ha : 0 < a) (hK : 0 < K) (hA : 0 < A)
    (he : 0 < ε) (k : ℕ) :
    ∃ N : ℝ, 0 < N ∧ ∀ {V R Y : Type} [Fintype V] [DecidableEq V] [Fintype R] [Fintype Y]
      (π₀ : Law Y) (ν : Y → Law R) (E : Y → R → Finset V)
      (σ : Law (Finset V)) (n d : ℝ),
      N ≤ n → 0 ≤ d → Array.Sampled σ n a K A B →
      SelfBound (π₀.joint ν) (anchor E) a K →
      testValue π₀ ν E d k σ ≤ penalty k d * priceBound a K + ε := by
  let b := a/((k:ℝ)+1)^2
  have hb : 0 < b := by unfold b; positivity
  have hba : b ≤ a := div_le_self ha.le (one_le_pow₀ (by simp))
  obtain ⟨m,e,he',h⟩ := transfer hK hb he
  have hr : 0 < radius a := lt_of_lt_of_le zero_lt_one (radius_pos _)
  let l := min e (precision K (radius a) 1 2)
  have hl : 0 < l := by unfold l precision; positivity
  obtain ⟨N,hN,hE⟩ := Array.lemmaE (max m 2) B ha hK hA hl
  refine ⟨N,hN,?_⟩
  intro V R Y _ _ _ _ π₀ ν E σ n d hn hd had hJ
  have hσ := had.self
  obtain ⟨X,_,μ,F,hpush,had⟩ := had
  obtain ⟨p,hs,_,hp'⟩ := hE μ F n hn had
  let τ := mixture μ p hs
  have hp (i) (hi : i < max m 2) : Array.error σ id τ (i+1) ≤ l := by
    rw [hpush,Array.imgError]
    exact hp' i hi
  have h₂ := second_bound π₀ ν E ha hK σ τ hσ hJ (fun i hi =>
    (hp i (hi.trans_le (le_max_right _ _))).trans (min_le_right _ _))
  have htest := h σ id τ (sample π₀ ν k) (unionRows (picked E)) (weaken σ id hσ hba)
    (test_bound π₀ ν E ha k hJ) (fun i hi =>
      (hp i (hi.trans_le (le_max_left _ _))).trans (min_le_left _ _))
    (event ν E k d) (event_bound ν E k d)
  have hx : |testValue π₀ ν E d k σ - testValue π₀ ν E d k τ| ≤ ε := by
    rw [← evaluate,← evaluate]
    exact htest
  have hp' : 0 ≤ penalty k d := by unfold penalty; positivity
  have hv : testValue π₀ ν E d k τ ≤ penalty k d * priceBound a K :=
    (mixed_bound μ p hs π₀ ν E hd k).trans (mul_le_mul_of_nonneg_left h₂ hp')
  linarith only [hv,(abs_le.mp hx).2]

end Barrier.Product
