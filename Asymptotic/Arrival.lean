module
public import Asymptotic.Disjoint
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Costs of disjoint late certificates versus a single short arrival. -/
noncomputable section
open Finset
namespace ErdosAsymptotic.Late

def fee (p : ℝ) (n l : ℕ) : ℝ := by
  classical
  exact if 240*n*p ≤ 1/2 then
    (if l = 0 then 0 else (80*p*l)^l) else (if l = 0 then 1 else 0)

theorem fee_nn {p : ℝ} (hp : 0 ≤ p) (n l : ℕ) : 0 ≤ fee p n l := by
  unfold fee
  split_ifs <;> positivity

theorem factorial_cost {p : ℝ} (hp : 0 ≤ p) (n l : ℕ) :
    (n.choose l : ℝ) * (80*p*l)^l ≤ (240*n*p)^l := by
  have hx : (l : ℝ)^l / (l.factorial : ℝ) ≤ (3:ℝ)^l := by
    refine (Real.pow_div_factorial_le_exp l (by positivity) l).trans ?_
    have he : Real.exp l = (Real.exp 1)^l := by rw [← Real.exp_natCast_mul, mul_one]
    rw [he]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  calc
    _ ≤ ((n : ℝ)^l / l.factorial) * (80*p*l)^l :=
      mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div _ _) (by positivity)
    _ = (80*n*p)^l * ((l : ℝ)^l / l.factorial) := by
      simp only [mul_pow, div_eq_mul_inv]; ring
    _ ≤ (80*n*p)^l * (3:ℝ)^l := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = _ := by rw [← mul_pow]; ring_nf

theorem geom_half {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2) (n : ℕ) :
    (∑ i ∈ range n, r^(i+1)) ≤ 2*r := by
  induction n with
  | zero => simp; positivity
  | succ n ih =>
    rw [sum_range_succ']
    have he : (∑ i ∈ range n, r^(i+1+1)) = r * ∑ i ∈ range n, r^(i+1) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => pow_succ' _ _
    rw [he]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left ih hr]

theorem short_hit {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (q : ℕ) :
    (q : ℝ) * p ≤ (1+q*p) * (1-(1-p)^q) := by
  have h : 1+(q:ℝ)*p ≤ (1+p)^q := one_add_mul_le_pow (by linarith) _
  have he : (1+p)^q * (1-p)^q ≤ (1:ℝ) := by
    rw [← mul_pow]
    apply pow_le_one₀
    · exact mul_nonneg (by positivity) (by linarith)
    · nlinarith [sq_nonneg p]
  have hq := (mul_le_mul_of_nonneg_right h (pow_nonneg (by linarith : 0 ≤ 1-p) q)).trans he
  linarith

theorem short_control {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ) :
    min 1 (480*n*p) ≤ 4800 * (1-(1-p)^(quota n)) := by
  have hn : (n:ℝ) ≤ 5*(quota n : ℝ) := by
    exact_mod_cast (show n ≤ 5 * quota n by unfold quota; omega)
  have h := short_hit hp hp' (quota n)
  have h0 : 0 ≤ 1-(1-p)^(quota n) :=
    sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
  by_cases hh : (quota n:ℝ)*p ≤ 1
  · apply min_le_of_right_le
    nlinarith [mul_le_mul_of_nonneg_right hn hp, mul_le_mul_of_nonneg_right hh h0]
  · apply min_le_of_left_le
    by_contra! he
    have hx : 1 - (1-p)^(quota n) < 1/2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hx.le
      (by positivity : 0 ≤ (quota n : ℝ)*p)]

theorem total_fee {α : Type*} (Z : Finset α) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (∑ D ∈ Z.powerset, fee p Z.card D.card) ≤ 4800 * (1-(1-p)^(quota Z.card)) := by
  classical
  refine le_trans ?_ (short_control hp hp' Z.card)
  rw [sum_powerset]
  simp_rw [sum_powersetCard _ _ (fee p Z.card), nsmul_eq_mul]
  rw [sum_range_succ']
  by_cases h : 240*(Z.card : ℝ)*p ≤ 1/2
  · have h0 : fee p Z.card 0 = 0 := by simp only [fee,ite_eq_left h,ite_true]
    rw [h0, mul_zero, add_zero]
    refine le_trans ?_ (show 2 * (240*(Z.card:ℝ)*p) ≤ min 1 (480*Z.card*p) from
      le_min (by linarith) (by linarith))
    refine le_trans ?_ (geom_half (by positivity) h Z.card)
    refine sum_le_sum fun i _ => ?_
    rw [show fee p Z.card (i+1) = (80*p*((i+1:ℕ):ℝ))^(i+1) by
      simp only [fee,ite_eq_left h, Nat.succ_ne_zero, ite_false]]
    exact factorial_cost hp _ _
  · have hge : 1 ≤ 480*(Z.card:ℝ)*p := by linarith
    simp only [fee,ite_eq_right h, min_eq_left hge]
    simp

end ErdosAsymptotic.Late
