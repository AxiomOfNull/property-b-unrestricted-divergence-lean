import Barrier.Outliers
import Barrier.Scales

noncomputable section
namespace Barrier.Restrict
open Real Finset ErdosAsymptotic ErdosAsymptotic.Grid

structure Calibrated (q : Rates) (A n η X B g : ℝ) : Prop where
  size : q.n = n
  normalization : q.z^2 = 1/(A*sqrt n)
  speed : q.R = (⌈1/η⌉₊:ℝ)
  lower : η/2 ≤ q.θ
  upper : q.θ ≤ η
  point : q.a = X/n
  pair : q.d = B/n^2
  width : q.tax*q.n-q.t*(g*n) = -(g^2*n/(8*q.R^2))

theorem calibrate {A n η X B g : ℝ} (hA : 0 < A) (hn : 0 < n)
    (he : 0 < η) (he' : η ≤ 1/4) (hX : 0 < X) (hb : B = X^2/η^2)
    (hf : X ≤ 2*η*n) (hg : 0 < g) (hg' : g ≤ 1) :
    ∃ q, Calibrated q A n η X B g := by
  let R := (⌈1/η⌉₊:ℝ)
  have hr : 1/η ≤ R := Nat.le_ceil _
  have hr' : R < 1/η+1 := Nat.ceil_lt_add_one (by positivity)
  have hrp : 0 < R := lt_of_lt_of_le (by positivity) hr
  have hr₁ : 1 ≤ R := (one_le_div he).mpr (by linarith) |>.trans hr
  let θ := 1/R
  have ht : 0 < θ := by unfold θ;positivity
  have ht' : θ ≤ η := (div_le_iff₀ hrp).mpr (by linarith [(div_le_iff₀ he).mp hr])
  have hl : η/2 ≤ θ := (le_div_iff₀ hrp).mpr
    (by linarith [(lt_div_iff₀ he).mp (show R-1 < 1/η by linarith)])
  have hp : (X/n)^2 ≤ θ*(B/n^2) := by
    rw [div_pow,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [hb,← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm θ]
    exact mul_le_mul_of_nonneg_left (by nlinarith : η^2 ≤ θ) (sq_nonneg _)
  let t := g/(4*R^2)
  have hmesh : t*R ≤ 1/4 := by
    unfold t
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hg' hrp.le]
  let q : Rates := ⟨n,θ,R,X/n,B/n^2,t,sqrt (1/(A*sqrt n)),ht,by linarith,hr₁,
    div_mul_cancel₀ _ hrp.ne',by positivity,(div_le_iff₀ hn).mpr
      (hf.trans (mul_le_mul_of_nonneg_right (by linarith) hn.le)),hp,
    by unfold t;positivity,hmesh⟩
  refine ⟨q,rfl,sq_sqrt (by positivity),rfl,hl,ht',rfl,rfl,?_⟩
  simp only [Rates.tax,q,t]
  field_simp
  <;> ring

theorem initial_size {A C : ℝ} {n : ℕ} {V : Type} {q : Rates} {H : Finset (Finset V)}
    (hC : 0 < C) (hA : 40*C ≤ A) (hn : 0 < n)
    (hz : q.z^2 = 1/(A*sqrt n)) (h : (H.card:ℝ) ≤ C*scale n) :
    (H.card:ℝ) * (q.z^2 * (1/2:ℝ)^n) ≤ 1/40 := by
  have ha : 0 < A := by linarith
  rw [hz,one_div,one_div,inv_pow,← mul_inv,← div_eq_mul_inv]
  rw [div_le_iff₀ (by positivity)]
  unfold scale at h
  linarith only [h,mul_le_mul_of_nonneg_right hA
    (show 0 ≤ 2^n*sqrt n by positivity)]

end Barrier.Restrict
