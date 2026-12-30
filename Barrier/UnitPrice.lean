import Barrier.PayContact

noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid Restrict Real Arena
open scoped Classical
variable {V I W : Type} [DecidableEq V] [Fintype V] [Fintype I] [Fintype W]

variable (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R j₀ lo hi : ℕ} [NeZero (size n k)]
    {A K α m g η X B p d ε : ℝ}

def costUnit (A : ℝ) (j : ℕ) :=
  4 * tracePrice 1 (height j) * (wide j)^3 * 403 * overhead * 2 * A^2 *
    exp (3+50*(1+4*((j:ℝ)+2)))

theorem unit_nn (A : ℝ) (j : ℕ) : 0 ≤ costUnit A j := by
  have := overhead_pos
  have := trace_nn zero_lt_one (height j)
  unfold costUnit wide;positivity

theorem trace_const (e : ℝ) (hn : 0 < n) : tracePrice ((n:ℝ)/2) e = tracePrice 1 e := by
  have hh : (0:ℝ) < n/2 := by positivity
  unfold tracePrice
  rw [← two_mul,Real.log_mul (by norm_num) hh.ne',add_sub_cancel_right,Real.log_one,sub_zero]
  norm_num

theorem price_unit (hs : Pruned q S A n η X B g) (hn : 0 < n) (hA : 0 < A)
    {i j : I} (hi : S.live (!c) i) (hj : S.live c j) (j₀ : ℕ) :
    tracePrice ((n:ℝ)/2) (height j₀)*levelPrice n j₀ (S.edge i) (S.edge j) / ((n:ℝ)/2)^2 =
      costUnit A j₀ * ((S.side q.z (!c)).w i * (S.side q.z c).w j) := by
  rw [trace_const _ hn,levelPrice,unscale S hA hn hs hi,unscale S hA hn hs hj]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_eq_iff (by positivity)]
  unfold costUnit
  generalize tracePrice 1 (height j₀) = x
  generalize wide j₀ = y
  generalize exp _ = z
  generalize (S.side q.z (!c)).w i = v
  generalize (S.side q.z c).w j = w
  linear_combination x*y^3*(403*n)*overhead*2*A^2*v*w*z * (Real.sq_sqrt hn'.le)

theorem charge_aux {a b c d e v x y : ℝ} (hn : 0 ≤ d*e)
    (he : a*b/c = d*e) (h : v*x ≤ y) : a*(v*(b*x))/c ≤ d*(e*y) := by
  calc
    _ = a*b/c*(v*x) := by ring
    _ ≤ _ := by rw [he,← mul_assoc d e y];exact mul_le_mul_of_nonneg_left h hn

theorem single_charge (hs : Pruned q S A n η X B g) (hn : 0 < n) (hA : 0 < A)
    {i j : I} (hi : S.live (!c) i) (hj : S.live c j)
    (j₀ : ℕ) {v x y : ℝ} (h : v*x ≤ y) :
    tracePrice ((n:ℝ)/2) (height j₀)*(v*(levelPrice n j₀ (S.edge i) (S.edge j)*x)) /
        ((n:ℝ)/2)^2 ≤ costUnit A j₀ * ((S.side q.z (!c)).w i * (S.side q.z c).w j * y) := by
  have hw := mul_nonneg ((S.side q.z (!c)).nn i) ((S.side q.z c).nn j)
  exact charge_aux (mul_nonneg (unit_nn A j₀) hw) (price_unit S q c hs hn hA hi hj j₀) h

end Barrier.Factory
