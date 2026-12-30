import Barrier.TrimCost

noncomputable section
namespace Barrier.Matrix
open Real

def momentCap (a K : ℝ) (k : ℕ) := (((k:ℝ)+1)/a)^k * exp a * K
def budget (a K : ℝ) (s : ℕ) := momentCap a K (s+3) + momentCap a K (s+4)
def tolerance (a K ε : ℝ) (s : ℕ) := (ε/6)^2 / (2 * budget a K s)

theorem positive_budget {a K : ℝ} (s : ℕ) (ha : 0 < a) (hK : 0 < K) : 0 < budget a K s := by
  unfold budget momentCap; positivity

theorem positive_tolerance {a K ε : ℝ} (s : ℕ) (ha : 0 < a) (hK : 0 < K) (he : 0 < ε) :
    0 < tolerance a K ε s :=
  div_pos (by positivity) (mul_pos (by norm_num) (positive_budget s ha hK))

theorem moment {X V : Type*} [Fintype X] [Fintype V] (μ : Law X) (q : Channel X V)
    {a K : ℝ} (k : ℕ) (ha : 0 < a)
    (hm : (μ.pair μ).avg (fun z => exp (3*a*q.energy z)) ≤ K) :
    (μ.pair μ).avg (fun z => q.energy z^k) ≤ momentCap a K k := by
  have h (z) : q.energy z^k ≤ (((k:ℝ)+1)/a)^k * exp a * exp (3*a*q.energy z) := by
    have hn := q.en_nn z
    have he : 1 ≤ exp (a*q.energy z) := one_le_exp (by positivity)
    refine le_trans ?_ (Law.poly_exp k ha hn)
    exact (pow_le_pow_left₀ hn (by linarith : q.energy z ≤ 1+q.energy z) k).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ he))
  refine (Law.mono _ h).trans ?_
  rw [Law.mul]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

/-- One uniform step of Lemma M. The shorter tuple cutoff L₀ may be
arbitrarily large. The returned L does not depend on any alphabet or law. -/
theorem lift_tail (s : ℕ) {a K ε : ℝ} (ha : 0 < a) (hK : 0 < K) (he : 0 < ε)
    (L₀ : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ {X A V : Type} [Fintype A] [Fintype V] [Fintype X]
      (μ : Law X) (p : Channel X A) (q : Channel X V)
      (D : (A × V) × V → Prop) (G : ((A × V) × V) × V → Prop),
      (∀ z, p.energy z = q.energy z ^ s) →
      (μ.pair μ).avg (fun z => exp (3*a*q.energy z)) ≤ K →
      (∀ a b c v, G (((a,b),c),v) → D ((a,b),c) ∧ D ((a,c),v) ∧ D ((a,v),b)) →
      tail μ (two p q) D L₀ ≤ tolerance a K ε s →
      tail μ (three p q) G L ≤ ε := by
  let U := budget a K s
  let t := tolerance a K ε s
  have hU : 0 < U := positive_budget _ ha hK
  have ht : 0 < t := positive_tolerance _ ha hK he
  let R := (L₀^2+1)*U/t
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨L,hL,h⟩ := threshold (K := K) s ha (show 0 < ε/2 by positivity) hR.le hU.le
  refine ⟨L,hL,?_⟩
  intro X A V _ _ _ μ p q D G hp hm hg h₀
  have h₃ : (μ.pair μ).avg (fun z => q.energy z^(s+3)) ≤ U :=
    (moment μ q _ ha hm).trans (le_add_of_nonneg_right (by unfold momentCap; positivity))
  have h₄ : (μ.pair μ).avg (fun z => q.energy z^(s+4)) ≤ U :=
    (moment μ q _ ha hm).trans (le_add_of_nonneg_left (by unfold momentCap; positivity))
  have hs := h μ p q _ hp hK hm h₃ h₄ (trimmed_ok μ p q D L R hR.le)
  have h₁ : (μ.pair μ).avg (fun z => (two p q).energy z * q.energy z) ≤ U := by
    simpa only [two,Channel.tensor_energy,hp,pow_succ] using h₃
  have h₂ : (μ.pair μ).avg (fun z => (two p q).energy z * q.energy z ^ 2) ≤ U := by
    simpa only [two,Channel.tensor_energy,hp,sq,← mul_assoc,pow_succ,pow_zero,mul_one] using h₄
  let B := dropSet μ (two p q) q D R
  have hd : squared μ (two p q) B ≤ 2*t := by
    refine (drop_loss μ (two p q) q D (L := L₀) hR h₁).trans ?_
    have he' : L₀^2 * (U/R) ≤ t := by
      rw [← mul_div_assoc,div_le_iff₀ hR]
      unfold R
      rw [mul_div_cancel₀ _ ht.ne']
      linarith
    change _ ≤ t at h₀
    linarith
  have hx : squared μ (three p q) (fun z => B z.1) ≤ ε/6 := by
    refine le_of_sq_le_sq ((extension_loss μ _ _ B).trans ?_) (by positivity)
    refine (mul_le_mul hd h₂ (Law.nonneg _ fun z => mul_nonneg (Channel.en_nn _ _) (sq_nonneg _))
      (by positivity)).trans_eq ?_
    change 2*((ε/6)^2/(2*U))*U = _
    field_simp
  refine (trim_cost μ p q D G L R hg).trans ?_
  unfold B at hx
  linarith only [hs,hx]

end Barrier.Matrix
