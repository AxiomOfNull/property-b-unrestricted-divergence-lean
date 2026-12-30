import Barrier.DenseSplit

noncomputable section
namespace Barrier.Triples
open Finset ErdosAsymptotic.Grid Plant
open scoped Classical
variable {V I Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]
namespace Trial
variable (t : Trial V I Ω) {J : Finset I}

theorem charge_miss (h : t.Inputs J) (hc : t.thin (t.common J)) :
    wt t.μ (t.anyMiss J)*t.n^2 ≤ 6*t.H*t.B*t.D*∑ v, t.pay J v := by
  have hh := h.small
  have hb := h.mass
  have hd : 0 ≤ t.D := zero_le_one.trans h.loss
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ (t.common J))
      (fun v _ _ => t.pay_nn h.toBounds v)) (by positivity))
  have ht : wt t.μ (t.anyMiss J) ≤ ∑ v ∈ t.common J, ∑ l, wt t.μ (t.omits J v l) := by
    refine le_trans (Triples.cover h.nn (t.common J)
      (fun v x => ∃ l ∈ univ, t.omits J v l x) (fun _ ha => ha)) ?_
    exact sum_le_sum fun v _ => Triples.cover h.nn univ (t.omits J v) (fun _ ha => ha)
  refine (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans ?_
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun v hv => ?_
  rw [sum_mul]
  refine (sum_le_sum fun l _ => t.charge_one h hc hv l).trans_eq ?_
  simp [Finset.sum_const];ring

def needle (J : Finset I) (v w : V) (l k : Fin 3) (i j : I) (x : Ω) :=
  v ≠ w ∧ l ≠ k ∧ v ∈ t.A i ∧ w ∈ t.A j ∧ t.low x (t.common J) ∧
    t.high x v ∧ t.high x w ∧ t.label x l = t.L i ∧ t.label x k = t.L j

def rate := t.H*t.B*t.D^2/t.n^4

theorem charge_needle (h : t.Inputs J) (hc : t.thin (t.common J))
    (v w : V) (l k : Fin 3) (i j : I) :
    wt t.μ (t.needle J v w l k i j) ≤
      t.rate * (t.r v * (if v ∈ t.A i then t.a i else 0)) *
        (t.r w * (if w ∈ t.A j then t.a j else 0)) := by
  have hr : 0 ≤ t.rate := by
    have hh := h.small
    have hb := h.mass
    unfold rate
    positivity
  have hv := h.speed v
  have hw := h.speed w
  have hi := h.weights i
  have hj := h.weights j
  by_cases h₁ : v ∈ t.A i
  case neg => simp [needle,h₁,wt,bit]
  by_cases h₂ : w ∈ t.A j
  case neg => simp [needle,h₂,wt,bit]
  rw [if_pos h₁,if_pos h₂]
  by_cases h₃ : v ≠ w
  case neg => simp only [needle,h₃, false_and,wt,bit, if_false,mul_zero,sum_const_zero];positivity
  by_cases h₄ : l ≠ k
  case neg => simp only [needle,h₄, false_and,and_false,wt,bit, if_false,mul_zero,sum_const_zero];positivity
  unfold needle
  simp only [h₁,h₂,and_iff_right h₃,and_iff_right h₄,true_and]
  refine (hc.2.2.2.2 v w l k i j h₃ h₄).trans_eq ?_
  have hn := h.base
  unfold rate
  field_simp
  <;> ring

theorem charge_pair (h : t.Inputs J) (hc : t.thin (t.common J)) (l k : Fin 3) :
    wt t.μ (t.sparsePair J l k) ≤ t.rate*t.rare J^2 := by
  let U := univ \ t.common J
  let P (v w : V) x := ∃ i ∈ J, ∃ j ∈ J, t.needle J v w l k i j x
  have hh : wt t.μ (t.sparsePair J l k) ≤ ∑ v ∈ U, ∑ w ∈ U,
      ∑ i ∈ J, ∑ j ∈ J, wt t.μ (t.needle J v w l k i j) := by
    refine le_trans (Triples.cover h.nn U (fun v x => ∃ w ∈ U, P v w x) ?_) ?_
    · rintro x ⟨v,hv,w,hw,h₁,h₂,h₃,h₄,h₅,⟨i,hi,hu,he⟩,j,hj,hu',he'⟩
      exact ⟨v,hv,w,hw,i,hi,j,hj,h₁,h₂,hu,hu',h₃,h₄,h₅,he,he'⟩
    refine sum_le_sum fun v _ => le_trans (Triples.cover h.nn U (P v) (fun _ ha => ha)) ?_
    refine sum_le_sum fun w _ => le_trans (Triples.cover h.nn J
      (fun i x => ∃ j ∈ J, t.needle J v w l k i j x) (fun _ ha => ha)) ?_
    exact sum_le_sum fun i _ => Triples.cover h.nn J (t.needle J v w l k i) (fun _ ha => ha)
  refine hh.trans ?_
  rw [sq, ← mul_assoc, rare,mul_sum _ _ t.rate, sum_mul]
  refine sum_le_sum fun v _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [occ,mul_sum,mul_sum _ _ t.rate,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [occ,mul_sum,mul_sum]
  exact sum_le_sum fun j _ => t.charge_needle h hc v w l k i j

end Trial
end Barrier.Triples
