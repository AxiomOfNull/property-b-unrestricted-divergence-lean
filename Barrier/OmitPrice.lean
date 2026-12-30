import Barrier.ShortPrice

noncomputable section
namespace Barrier.Triples
open Finset ErdosAsymptotic.Grid Plant
open scoped Classical
variable {V I Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]
namespace Trial
variable (t : Trial V I Ω) {J : Finset I}

open ErdosAsymptotic.Distance
def pay (J : Finset I) (v : V) := t.r v * omitFee t.Q (t.q J) (t.miss J v)

theorem pay_nn (h : t.Bounds) (v : V) : 0 ≤ t.pay J v := by
  have hm := t.miss_nn h J v
  have hu := t.occ_nn h J v
  have hn := t.miss_occ J v
  have hq : 0 ≤ t.q J := by linarith
  refine mul_nonneg (h.speed _) ?_
  unfold omitFee
  split
  · exact le_min h.cap.le hm
  exact div_nonneg (mul_nonneg h.cap.le (by linarith)) hq

theorem paid_caps (T : Finset I) (S : Finset V) (h : t.Bounds)
    (hq : t.Q ≤ t.q (ready T t.A S)) :
    ∑ v, t.pay (ready T t.A S) v ≤ 8*t.caps T S := by
  rw [caps,omission,mul_sum]
  refine sum_le_sum fun v _ => ?_
  unfold curve
  rw [t.deleted]
  let J := ready T t.A S
  have hm := t.miss_nn h J v
  have hh : t.miss J v ≤ t.q J := by linarith [t.miss_occ J v,t.occ_nn h J v]
  have hp := mul_le_mul_of_nonneg_left (omit_local h.cap hq hm hh) (h.speed v)
  unfold potential at hp
  refine hp.trans_eq ?_
  change _ = 8*(t.r v*t.miss J v*(t.q J/(t.Q+t.q J)-t.miss J v/(t.Q+t.miss J v)))
  simp only [J];ring

theorem pay_rare (h : t.Bounds) (hq : 0 < t.q J) :
    t.Q * t.rare J ≤ t.q J * ∑ v, t.pay J v := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ (univ \ t.common J))
      (fun v _ _ => t.pay_nn h v)) hq.le)
  rw [rare,mul_sum,mul_sum]
  refine sum_le_sum fun v hv => ?_
  have hn : ¬ 2*t.miss J v ≤ t.q J :=
    fun hh => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _,hh⟩)
  rw [pay,omitFee,ite_eq_right hn,show t.q J-t.miss J v = t.occ J v by linarith [t.miss_occ J v]]
  exact le_of_eq (by field_simp)

theorem low_common (h : t.Inputs J) (hq : t.Q ≤ t.q J)
    (hn : t.n*t.q J ≤ t.D*t.rare J) :
    wt t.μ (t.win J)*t.n^2 ≤ t.H*t.B*t.D*(∑ v, t.pay J v) := by
  have h₁ := h.cap.trans_le hq
  have h₂ := h.base
  have hc := h.cap
  have he := h.small
  have hb := h.mass
  have hd : 0 ≤ t.D := zero_le_one.trans h.loss
  have hw : wt t.μ (t.win J) ≤ t.B :=
    (sum_le_sum fun x _ => mul_le_of_le_one_right (h.nn x) (by unfold bit;split <;> norm_num)).trans h.sum
  have haux : t.n^2*t.q J ≤ (t.Q*t.H)*(t.D*t.rare J) := by
    rw [sq,mul_assoc]
    exact mul_le_mul h.enough hn (by positivity) (by positivity)
  apply le_of_mul_le_mul_right _ h₁
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hw (sq_nonneg t.n)) h₁.le) ?_
  linarith only [mul_le_mul_of_nonneg_left haux hb,
    mul_le_mul_of_nonneg_left (t.pay_rare h.toBounds h₁) (by positivity : 0 ≤ t.H*t.B*t.D)]

end Trial
end Barrier.Triples
