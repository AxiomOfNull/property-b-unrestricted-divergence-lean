import Barrier.RateChoice

noncomputable section
namespace Barrier.Restrict
open Real Finset ErdosAsymptotic.Grid
variable {V I : Type} [DecidableEq V] [Fintype I]

open ErdosAsymptotic
variable {q : Rates} {A n η X B g : ℝ} {s : Board V I}

/-- At the scaled thresholds, the probability of the heavy protected side
has no inverse-power loss in the protection parameter. -/
theorem Board.heavy_bound (h : s.Reduced q) (hq : Calibrated q A n η X B g)
    (hn : 0 < n) (hx : 0 < X) (hb : 0 < B) (c : Bool) {τ : ℝ} (ht : 0 < τ) :
    s.mass q c (fun i => τ*n ≤ q.R*(s.one i+s.two i)) ≤
      5/2 * exp (25/2-τ*X/16) + 80*X/(τ*B) := by
  let k := τ*n*q.θ/2
  have he := q.positive
  have hk : 0 < k := by unfold k;positivity
  have eq (i : I) : (τ*n ≤ q.R*(s.one i+s.two i)) ↔ (2*k ≤ s.one i+s.two i) := by
    rw [← mul_le_mul_iff_right₀ he,← mul_assoc q.θ q.R,q.mean,one_mul]
    unfold k
    constructor <;> intro a <;> linarith
  simp_rw [eq]
  refine (Board.protected_heavy h c hk).trans_eq ?_
  have h₁ : q.a*k/(8*q.θ) = τ*X/16 := by rw [hq.point];unfold k;field_simp;norm_num
  rw [h₁]
  congr 1
  rw [Rates.price,hq.pair,hq.point]
  unfold k
  field_simp
  <;> ring

structure Pruned (q : Rates) (s : Board V I) (A n η X B g : ℝ) : Prop where
  scale : Calibrated q A n η X B g
  reduced : s.Reduced q
  irregular : ∀ c, s.mass q c (fun i => g*n ≤ |s.width q i-n|) ≤
      5/2 * exp (-(g^2*n/(8*q.R^2)))
  protected_mass : ∀ c τ, 0 < τ →
    s.mass q c (fun i => τ*n ≤ q.R*(s.one i+s.two i)) ≤
      5/2 * exp (25/2-τ*X/16) + 80*X/(τ*B)

/-- The input is a completely unrestricted obstruction. The thresholds
involving η and X control n only. No bound on the support is used. -/
theorem signed_restriction [Fintype V] {m : ℕ} {C : ℝ} (H : Finset (Finset V))
    (hu : Uniform m H) (hbad : ¬ PropertyB H)
    (hC : 0 < C) (hA : 40*C ≤ A) (hsize : (H.card:ℝ) ≤ C*scale m)
    (hn : 0 < m) (he : 0 < η) (he' : η ≤ 1/4) (hx : 0 < X) (hb : B = X^2/η^2)
    (hf : X ≤ 2*η*m) (hg : 0 < g) (hg' : g ≤ 1) :
    ∃ q : Rates, ∃ s : Board V (↥H), Pruned q s A m η X B g := by
  have hm : (0:ℝ) < m := by exact_mod_cast hn
  obtain ⟨q,hq⟩ := calibrate (by linarith : 0 < A) hm he he' hx hb hf hg hg'
  obtain ⟨s,hs⟩ := Board.reduce q H hu hbad hq.size
    (initial_size hC hA hn hq.normalization hsize)
  refine ⟨q,s,hq,hs,fun c => ?_,fun c τ ht =>
    Board.heavy_bound hs hq hm hx (by rw [hb];positivity) c ht⟩
  have h := Board.outliers hs c (g*m)
  rw [hq.width,hq.size] at h
  exact h

end Barrier.Restrict
