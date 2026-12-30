import Barrier.AcrossMasks

noncomputable section
namespace Barrier.Triples
open Finset ErdosAsymptotic.Grid Plant
open scoped Classical
variable {V I Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]

variable {U : Type} [Fintype U] [Nonempty U]
namespace Plan
variable (p : Plan V I U) (d c w : ℕ) (S : Finset V)

def toll := Real.log (p.n+p.Q)-Real.log p.n+2

theorem integrate (T : Finset I) (h : p.Valid)
    {D : ℝ} (hD : 0 < D) {L : ℕ} (hm : Mesh p.time (fun v => p.r v/D) L)
    (W : I → ℝ) (hw : ∀ i ∈ T, 0 ≤ W i)
    (q : ℕ → ℝ) (hn : ∀ k < L, 0 ≤ q k)
    (hq : ∀ i ∈ T, ∀ k < L, q k * pr (fun y => p.A i ⊆ mask p.time (k+1) y) * D ≤ W i)
    (d c : ℕ → ℕ) (m : ℝ)
    (cond : ∀ k < L, 0 < q k → d k ≤ c k ∧
       (∀ Y, p.highBound (d k) (k+1) Y) ∧ (∀ Y, p.qualified (c k) (k+1) Y T m)) :
    (∑ k ∈ range L, q k * p.score (d k) (c k) (k+1) T)*p.n^2 ≤
      288*p.H*p.D^2*p.toll*(∑ i ∈ T, p.a i*W i) := by
  let t := p.trial 0 0 0 ∅
  have ht := t.total_cost T (p.bounds 0 0 0 ∅ h le_rfl) hD hm hw hq
  have he : Trial.average p.time q L (p.bill T) ≤ 2*p.toll*(∑ i ∈ T, p.a i*W i) := ht
  have hh := h.small
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left he
    (show 0 ≤ 144*p.H*p.D^2 by positivity)).trans_eq (by ring))
  rw [sum_mul,Trial.average,mul_sum]
  refine sum_le_sum fun k hk => ?_
  have h₁ := mem_range.mp hk
  rw [mul_assoc,mul_left_comm (144*p.H*p.D^2)]
  rcases (hn k h₁).eq_or_lt with ha|ha
  · rw [← ha,zero_mul,zero_mul]
  obtain ⟨ho,hu,hc⟩ := cond k h₁ ha
  exact mul_le_mul_of_nonneg_left (p.count_all _ _ _ h ho hu T hc) ha.le

end Plan
end Barrier.Triples
