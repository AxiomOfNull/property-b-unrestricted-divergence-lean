import Barrier.MomentPrice

noncomputable section
namespace Barrier.Triples
open Finset ErdosAsymptotic.Grid Plant
open scoped Classical
variable {V I Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]
namespace Trial
variable (t : Trial V I Ω) {J : Finset I}

theorem log_drop {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x-y ≤ x*(Real.log x-Real.log y) := by
  have hh := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at hh
  have h := mul_le_mul_of_nonneg_left hh hx.le
  rw [mul_sub x (y/x),mul_div_cancel₀ _ hx.ne'] at h
  linarith

theorem bill_bound (T : Finset I) (S : Finset V)
    (h : t.Bounds) (hs : t.q (ready T t.A S) ≤ t.Q) :
    t.bill (ready T t.A S) ≤ 2*(t.n+t.q (ready T t.A S))*t.logs T S := by
  rw [moment,logs,omission,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  let J := ready T t.A S
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  have hq : 0 ≤ t.q J := sum_nonneg fun _ _ => h.weights _
  have ho := t.miss_occ J v
  have hu := t.occ_nn h J v
  have hm := t.miss_nn h J v
  have hs' : t.miss J v ≤ t.Q := (show t.miss J v ≤ t.q J by linarith).trans hs
  rw [mul_left_comm (t.n+_),logCap,logCap,t.deleted,min_eq_right hs',
    min_eq_right (show load T t.A t.a S ≤ t.Q from hs)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (h.speed v) hm)
  have hn := h.base
  rw [sub_sub_sub_cancel_right]
  exact (show t.occ J v = (t.n+t.q J) - (t.n+t.miss J v) by linarith).trans_le
    (log_drop (by positivity) (by positivity))

theorem small_count (T : Finset I) (S : Finset V) (h : t.Inputs (ready T t.A S))
    (hs : t.q (ready T t.A S) ≤ t.Q) :
    wt t.μ (t.win (ready T t.A S))*t.n^2 ≤ 6*t.H*t.B*t.D*t.logs T S := by
  have hn := h.base
  have hh := h.small
  have hb := h.mass
  have hd : 0 ≤ t.D := le_trans zero_le_one h.loss
  have hq : 0 ≤ t.q (ready T t.A S) := sum_nonneg fun _ _ => h.weights _
  apply le_of_mul_le_mul_right _ (show 0 < t.n+t.q (ready T t.A S) by positivity)
  refine (t.pair_charge h).trans ?_
  exact (mul_le_mul_of_nonneg_left (t.bill_bound T S h.toBounds hs)
    (by positivity : 0 ≤ 3*t.H*t.B*t.D)).trans_eq (by ring)

theorem log_good (h : t.Bounds) (T : Finset I) :
    Monotone (t.logCap T) ∧ ∀ S, 0 ≤ t.logCap T S ∧
    t.logCap T S ≤ Real.log (t.n+t.Q)-Real.log t.n := by
  have hn := h.base
  have hz (S) : 0 ≤ min t.Q (load T t.A t.a S) :=
    le_min h.cap.le (sum_nonneg fun _ _ => h.weights _)
  refine ⟨fun S U he => ?_,fun S => ⟨?_,?_⟩⟩
  · refine sub_le_sub ?_ le_rfl
    exact Real.log_le_log (add_pos_of_pos_of_nonneg hn (hz S))
      (add_le_add le_rfl (min_le_min le_rfl (sum_le_sum_of_subset_of_nonneg
        (fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,((mem_filter.mp hi).2).trans he⟩)
        (fun i _ _ => h.weights i))))
  · exact sub_nonneg.mpr (Real.log_le_log hn (le_add_of_nonneg_right (hz S)))
  exact sub_le_sub (Real.log_le_log (add_pos_of_pos_of_nonneg hn (hz S))
    (add_le_add le_rfl (min_le_left _ _))) le_rfl

end Trial
end Barrier.Triples
