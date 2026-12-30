import Barrier.SparsePrice
import Barrier.CostIntegral
noncomputable section
namespace Barrier.Triples
open Finset ErdosAsymptotic.Grid Plant
open scoped Classical
variable {V I Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]
namespace Trial
variable (t : Trial V I Ω) {J : Finset I}

theorem paired (h : t.Inputs J) (hc : t.thin (t.common J)) :
    wt t.μ (t.anyPair J) ≤ 9 * (t.rate*t.rare J^2) := by
  refine le_trans (Triples.cover h.nn univ
    (fun l x => ∃ k ∈ univ, t.sparsePair J l k x) (fun _ ha => ha)) ?_
  have hh (l : Fin 3) :
      wt t.μ (fun x => ∃ k ∈ univ, t.sparsePair J l k x) ≤
        ∑ _k : Fin 3, t.rate*t.rare J^2 :=
    (Triples.cover h.nn univ (t.sparsePair J l) (fun _ ha => ha)).trans
      (sum_le_sum fun k _ => t.charge_pair h hc l k)
  refine (sum_le_sum fun l _ => hh l).trans_eq ?_
  simp [Finset.sum_const];ring

theorem pay_pair (T : Finset I) (S : Finset V)
    (h : t.Inputs (ready T t.A S)) (hc : t.thin (t.common (ready T t.A S)))
    (hq : 0 < t.q (ready T t.A S)) :
    wt t.μ (t.anyPair (ready T t.A S))*t.n^2 ≤ 144*t.H*t.B*t.D^2*t.square T S := by
  have hn := h.base
  have hh := h.small
  have hb := h.mass
  let J := ready T t.A S
  rcases t.square_cases h.toBounds T S hq with h₁|h₁
  · have hr : 0 ≤ t.rate := by unfold rate;positivity
    refine (mul_le_mul_of_nonneg_right ((t.paired h hc).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ hr) (by norm_num))) (sq_nonneg _)).trans_eq ?_
    unfold rate
    field_simp
    <;> ring
  have hm : wt t.μ (t.anyPair J) ≤ t.H*t.B := by
    refine le_trans ?_ hc.1
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (bit_under fun ⟨_,_,_,_,_,_,_,_,_,_,hl,_⟩ => hl) (h.nn x)
  have hs := t.square_nn h.toBounds T S
  have h₂ : 1 ≤ t.D^2 := one_le_pow₀ h.loss
  refine (mul_le_mul hm h₁ (sq_nonneg _) (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ t.H*t.B*t.square T S),
    show 0 ≤ t.H*t.B*t.square T S by positivity]

theorem cost_nn (T : Finset I) (S : Finset V) (h : t.Bounds)
    (f : I → Finset V → ℝ) (hm : ∀ i, Monotone (f i)) : 0 ≤ t.cost T S f :=
  sum_nonneg fun i _ => mul_nonneg (h.weights i)
    (loss_nn h.speed (fun _ _ hs => hm i (union_subset_union hs Subset.rfl)) S)



theorem master_count (T : Finset I) (S : Finset V) (h : t.Inputs (ready T t.A S)) :
    wt t.μ (t.win (ready T t.A S))*t.n^2 ≤ 144*t.H*t.B*t.D^2*t.total T S := by
  let J := ready T t.A S
  have hh := h.small
  have hb := h.mass
  have hd : 0 ≤ t.D := zero_le_one.trans h.loss
  have hs := t.square_nn h.toBounds T S
  have hl : 0 ≤ t.logs T S := t.cost_nn T S h.toBounds _ (fun _ => (t.log_good h.toBounds T).1)
  have hc : 0 ≤ t.caps T S := t.cost_nn T S h.toBounds _ (fun _ => (curve_good T t.A h.weights h.cap).1)
  have h₂ : t.D ≤ t.D^2 := by nlinarith only [h.loss]
  have up (z : ℝ) (hz : 0 ≤ z) : 6*t.H*t.B*t.D*z ≤ 144*t.H*t.B*t.D^2*z ∧
      48*t.H*t.B*t.D*z ≤ 144*t.H*t.B*t.D^2*z := by
    constructor <;> linarith only [mul_le_mul_of_nonneg_left h₂
      (show 0 ≤ t.H*t.B*z by positivity),show 0 ≤ t.H*t.B*t.D*z by positivity]
  rw [total,mul_add,mul_add]
  rcases le_total (t.q J) t.Q with hq|hq
  · exact (t.small_count T S h hq).trans ((up _ hl).1.trans
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))))
  have hp := t.paid_caps T S h.toBounds hq
  refine le_trans ?_ (add_le_add_left (le_add_of_nonneg_left
    (show 0 ≤ 144*t.H*t.B*t.D^2*t.logs T S by positivity)) _)
  rcases h.typical with ht|ht
  · refine le_trans (mul_le_mul_of_nonneg_right
      (either h.nn (t.anyMiss J) (t.anyPair J) (fun _ => t.split h.order)) (sq_nonneg t.n)) ?_
    rw [add_mul]
    refine add_le_add ((t.charge_miss h ht).trans (?_ : _ ≤ 48*t.H*t.B*t.D*t.caps T S) |>.trans
      (up _ hc).2) (t.pay_pair T S h ht (h.cap.trans_le hq))
    linarith only [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ t.H*t.B*t.D)]
  refine le_trans (t.low_common h hq ht) (le_trans ?_ ((up _ hc).2.trans
    (le_add_of_nonneg_right (by positivity))))
  linarith only [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ t.H*t.B*t.D),
    show 0 ≤ t.H*t.B*t.D*t.caps T S by positivity]

end Trial
end Barrier.Triples
