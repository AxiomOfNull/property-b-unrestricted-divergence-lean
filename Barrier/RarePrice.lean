import Barrier.RareMoment

noncomputable section
namespace Barrier.Triples
open Finset ErdosAsymptotic.Grid Plant
open scoped Classical
variable {V I Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]
namespace Trial
variable (t : Trial V I Ω) {J : Finset I}

theorem square_nn (h : t.Bounds) (T : Finset I) (S : Finset V) :
    0 ≤ t.square T S := by
  refine sum_nonneg fun i _ => mul_nonneg (h.weights i) (loss_nn h.speed ?_ S)
  exact fun _ _ hh => (curve_good T t.A (t.slope_nn h i)
    (sq_pos_of_pos h.base)).1 (union_subset_union hh Subset.rfl)

theorem square_pay (h : t.Bounds) (T : Finset I) (S : Finset V)
    (hq : 0 < t.q (ready T t.A S)) :
    t.n^2 * t.rare (ready T t.A S)^2 ≤
      4*(t.n^2+t.rare (ready T t.A S))^2 * t.square T S := by
  let J := ready T t.A S
  let R := t.rare J
  let b := t.n^2
  let Q := t.q J
  have hnn : 0 < Q := hq
  have hb : 0 < b := sq_pos_of_pos h.base
  have h₁ : (Q*R)^2 ≤ (2*∑ i ∈ J, t.a i*t.lost J i)^2 :=
    pow_le_pow_left₀ (mul_nonneg hq.le (t.rare_nn h J)) (t.lost_average h J) 2
  have h₂ := t.weighted_cs h J (t.lost J)
  have h₃ : b * (∑ i ∈ J, t.a i*t.lost J i*t.lost J i) ≤
      (b+R)^2 * (Q*t.square T S) := by
    unfold square cost
    simp only [mul_sum]
    refine sum_le_sum fun i hi => ?_
    convert mul_le_mul_of_nonneg_left (t.price_one h T S i hi) (h.weights i) using 1
    · simp only [J,b];ring
    · unfold slope; simp only [J,Q,R,b];ring
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hq)
  change Q^2 * (b*R^2) ≤ Q^2 * (4*(b+R)^2*t.square T S)
  have haux : Q^2*R^2 ≤ 4*(Q * ∑ i ∈ J, t.a i*t.lost J i*t.lost J i) := by
    simp only [mul_pow] at h₁
    unfold Q at h₁
    unfold Q
    linarith only [h₁,h₂]
  linarith only [mul_le_mul_of_nonneg_left haux hb.le,
    mul_le_mul_of_nonneg_left h₃ hnn.le]

theorem square_cases (h : t.Bounds) (T : Finset I) (S : Finset V)
    (hq : 0 < t.q (ready T t.A S)) :
    t.rare (ready T t.A S)^2 ≤ 16*t.n^2*t.square T S ∨
    t.n^2 ≤ 16*t.square T S := by
  let R := t.rare (ready T t.A S)
  let b := t.n^2
  have hb : 0 < b := sq_pos_of_pos h.base
  have hp : b * R^2 ≤ 4*(b+R)^2*t.square T S := t.square_pay h T S hq
  have hr : 0 ≤ R := t.rare_nn h _
  rcases le_total R b with h₀ | h₀
  · left
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ b+R) (by linarith : b+R ≤ 2*b) 2
    apply le_of_mul_le_mul_left _ hb
    change b*R^2 ≤ b*(16*b*t.square T S)
    linarith only [hp,mul_le_mul_of_nonneg_right hh (t.square_nn h T S)]
  right
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ b+R) (by linarith : b+R ≤ 2*R) 2
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (hb.trans_le h₀))
  change b*R^2 ≤ _
  linarith only [hp,mul_le_mul_of_nonneg_right hh (t.square_nn h T S)]

end Trial
end Barrier.Triples
