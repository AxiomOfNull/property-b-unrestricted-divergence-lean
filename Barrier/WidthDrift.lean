import Barrier.RWeights

noncomputable section
namespace Barrier.Restrict
open Real Finset ErdosAsymptotic.Grid

/-- Uniform data for deterministic restriction. z² is the unit of row mass. -/
structure Rates where
  n : ℝ
  θ : ℝ
  R : ℝ
  a : ℝ
  d : ℝ
  t : ℝ
  z : ℝ
  positive : 0 < θ
  small : θ ≤ 1/2
  speed : 1 ≤ R
  mean : θ*R = 1
  point : 0 < a
  fine : a ≤ 4*θ
  pair : a^2 ≤ θ*d
  tau : 0 < t
  mesh : t*R ≤ 1/4

namespace Rates
variable (q : Rates)
def tax := 2*(q.t*q.R)^2
def price := q.d/(16*q.θ*q.a)
theorem dpos : 0 < q.d := pos_of_mul_pos_right (lt_of_lt_of_le (sq_pos_of_pos q.point) q.pair) q.positive.le
theorem price_pos : 0 < q.price := div_pos q.dpos (mul_pos (mul_pos (by norm_num) q.positive) q.point)
theorem paid : q.price*(4*q.θ*q.a) = q.d/4 := by
  have := q.positive
  have := q.point
  unfold price; field_simp; ring

theorem single_tilt {v : ℝ} (hv : v = q.t ∨ v = -q.t) :
    q.θ*exp (v*(q.R-1)-q.tax) + (1-q.θ)*exp (-v-q.tax) ≤ 1 := by
  have hr := q.speed
  have ht := q.tau
  have hz := q.mesh
  have hp := q.positive
  have hs := q.small
  have hle : q.t ≤ q.t*q.R := le_mul_of_one_le_right ht.le hr
  have bound (x : ℝ) (hl : -(q.t*q.R) ≤ x) (hu : x ≤ q.t*q.R) :
      exp (x-q.tax) ≤ 1+x := by
    refine le_trans (exp_le_exp.mpr ?_) (tilt (z:=x) (by linarith))
    unfold tax
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
  have h₁ := bound (v*(q.R-1)) (by rcases hv with rfl|rfl <;> linarith)
    (by rcases hv with rfl|rfl <;> linarith)
  have h₂ := bound (-v) (by rcases hv with rfl|rfl <;> linarith)
    (by rcases hv with rfl|rfl <;> linarith)
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ hp.le)
    (mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ 1-q.θ))).trans ?_
  linarith only [congrArg (fun x => v*x) q.mean]

theorem double_tilt {v : ℝ} (hv : v = q.t ∨ v = -q.t) :
    q.θ*exp ((v*(q.R-1)-q.tax)*2) ≤ 1 := by
  have ht := q.tau
  have hz := q.mesh
  have hle : q.t ≤ q.t*q.R := le_mul_of_one_le_right ht.le q.speed
  have hnn : 0 ≤ q.tax := by unfold tax; positivity
  have h : (v*(q.R-1)-q.tax)*2 ≤ 1/2 := by rcases hv with rfl|rfl <;> linarith
  have hh := protect (b:=1/2) (by norm_num) le_rfl
  exact (mul_le_mul_of_nonneg_left ((exp_le_exp.mpr h).trans hh) q.positive.le).trans
    (by linarith [q.small])

/-- k is the number of queried members. On a double hit both color responses die. -/
theorem width_unit {v x k w u r : ℝ} (hv : v = q.t ∨ v = -q.t) (hw : 0 ≤ w)
    (hk : k = 0 ∨ k = 1 ∨ k = 2)
    (hc : u+r ≤ 2*w) (hkill : k = 2 → u+r = 0) :
    avg q.θ (w * exp (x+(v*(q.R-1)-q.tax)*k))
      (u * exp (x+(-v-q.tax)*k)) (r * exp (x+(-v-q.tax)*k)) ≤ w*exp x := by
  unfold avg
  rw [← add_mul]
  have hp := q.positive
  have hs := q.small
  rcases hk with rfl|rfl|rfl
  · simp only [mul_zero,add_zero]
    linarith only [mul_nonneg (show 0 ≤ 1-q.θ by linarith)
      (mul_nonneg (sub_nonneg.mpr hc) (exp_pos x).le)]
  · simp only [mul_one,exp_add]
    linarith only [mul_le_mul_of_nonneg_right (q.single_tilt hv) (mul_nonneg hw (exp_pos x).le),
      mul_nonneg (show 0 ≤ 1-q.θ by linarith) (mul_nonneg (sub_nonneg.mpr hc)
        (mul_nonneg (exp_pos x).le (exp_pos (-v-q.tax)).le))]
  rw [hkill rfl,zero_mul,mul_zero,add_zero,exp_add]
  linarith only [mul_le_mul_of_nonneg_right (q.double_tilt hv) (mul_nonneg hw (exp_pos x).le)]

end Rates
end Barrier.Restrict
