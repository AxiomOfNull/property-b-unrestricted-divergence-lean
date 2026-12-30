import Barrier.Contrast

noncomputable section
namespace Barrier.Triples
open Finset ErdosAsymptotic.Grid Plant
open scoped Classical
variable {V I Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]
namespace Trial
variable (t : Trial V I Ω) {J : Finset I}

theorem direct (h : t.Inputs J) :
    wt t.μ (t.win J) * t.n^3 ≤ t.H*t.B*t.D * t.bill J := by
  let P i j x := t.diff i j x ∧ t.label x 0 = t.L i ∧ t.label x 1 = t.L j
  have hn := h.base
  refine le_trans (mul_le_mul_of_nonneg_right (Triples.cover h.nn J
    (fun i x => ∃ j ∈ J, P i j x) (fun _ h' => t.win_diff h')) (by positivity)) ?_
  rw [sum_mul,bill,mul_sum]
  refine sum_le_sum fun i hi => ?_
  refine le_trans (mul_le_mul_of_nonneg_right (Triples.cover h.nn J (P i)
    (fun _ h' => h')) (by positivity)) ?_
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun j hj => ?_
  let b := t.H*t.B*t.D*t.a i*t.a j/t.n^3
  refine (mul_le_mul_of_nonneg_right (t.contrast h.toBounds i j
    (fun x => t.label x 0 = t.L i ∧ t.label x 1 = t.L j) b ?_) (by positivity)).trans_eq ?_
  · intro v
    refine ((h.tail i hi).2.2.2.1 v 0 1 i j (by decide)).trans_eq ?_
    unfold b;ring
  unfold b;field_simp

theorem reference (h : t.Inputs J) :
    wt t.μ (t.win J)*t.n^2*t.q J ≤ 2*(t.H*t.B*t.D*t.bill J) := by
  rw [q,mul_sum,bill,mul_sum,mul_sum]
  have hn := h.base
  refine sum_le_sum fun z hz => ?_
  let U i x := t.diff i z x ∧ t.label x 0 = t.L i
  let W i x := t.diff z i x ∧ t.label x 1 = t.L i
  rw [mul_assoc]
  have hmul := mul_nonneg (sq_nonneg t.n) (h.weights z)
  refine (mul_le_mul_of_nonneg_right (Triples.cover h.nn J (fun i x => U i x ∨ W i x)
    (fun _ hx => t.vs_reference h.order z hx)) hmul).trans ?_
  rw [sum_mul,mul_sum,mul_sum]
  refine sum_le_sum fun i hi => ?_
  let b := t.H*t.B*t.D*t.a i/t.n^2
  have hu : wt t.μ (U i) ≤ b*t.dist₂ i z := by
    refine t.contrast h.toBounds i z _ b fun v => ?_
    exact ((h.tail i hi).2.2.1 v 0 i).trans_eq (by unfold b;ring)
  have hw : wt t.μ (W i) ≤ b*t.dist₂ z i := by
    refine t.contrast h.toBounds z i _ b fun v => ?_
    exact ((h.tail z hz).2.2.1 v 1 i).trans_eq (by unfold b;ring)
  refine (mul_le_mul_of_nonneg_right ((either h.nn (U i) (W i) (fun _ hh => hh)).trans
    (add_le_add hu hw)) hmul).trans_eq ?_
  rw [show t.dist₂ i z = t.dist₂ z i from add_comm _ _]
  unfold b
  field_simp
  <;> ring

theorem pair_charge (h : t.Inputs J) :
    wt t.μ (t.win J)*t.n^2*(t.n+t.q J) ≤ 3*t.H*t.B*t.D*t.bill J := by
  linarith only [t.direct h,t.reference h]

end Trial
end Barrier.Triples
