module
public import Asymptotic.Sparse
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ErdosAsymptotic.Window

/-- A uniform bound on the low-count probability, the trace marking rate
and the cost of the reciprocal low-count bound. All ranks may be in grid units. -/
theorem marks {k j w c d N A h : ℝ}
    (hA : A = j+1) (hj : 1 ≤ j) (hjk : j ≤ k) (hh : 0 ≤ h) (hhj : h ≤ j)
    (hn : 0 < N) (hc : N/4 ≤ c) (hcw : c ≤ w) (_hw : w ≤ N)
    (_hd : 0 ≤ d) (_hdw : d ≤ w) (hwj : w ≤ N*(1/2+1/j))
    (hwc : (w-c)*k = (A+h)*N) (hwd : (w-d)*k ≤ 3*j*N) :
    let B := Real.exp (30-2*A-2*h)*(1+24*j)
    Real.exp (-(w-c)/w*(k-1-k/j))*(1+2*k*(w-c)/c) ≤ B ∧
      1-d/w ≤ (12*j)/k ∧ k ≤ (k*Real.exp (4*A))*B := by
  intro B
  have hj' : 0 < j := by linarith
  have hk' : 0 < k := hj'.trans_le hjk
  have hc' : 0 < c := by linarith
  have hw' : 0 < w := hc'.trans_le hcw
  have hx : 0 ≤ A+h := by linarith
  have hu : A+h ≤ 3*j := by linarith
  have hN : N ≤ 4*c := by linarith
  have hW : N ≤ 4*w := by linarith
  have hu' : (A+h)*N ≤ 12*j*c := by
    exact (mul_le_mul hu hN hn.le (by positivity)).trans_eq (by ring)
  have h₁ : (2*w-N)*j ≤ 4*w := by
    rcases le_total (2*w) N with h|h
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hj'.le).trans (by positivity)
    · field_simp at hwj
      linarith
  have he : -(w-c)/w*(k-1-k/j) ≤ 30-2*A-2*h := by
    have h₂ := mul_le_mul_of_nonneg_left h₁ hx
    have h₃ := mul_le_mul_of_nonneg_right hu hw'.le
    have h₄ := mul_le_mul_of_nonneg_right hcw hj'.le
    have h₅ := mul_nonneg hj'.le hc'.le
    have h₆ := congrArg (fun x => x*j) hwc
    have h₇ := mul_nonneg hw'.le hj'.le
    field_simp
    linarith only [h₂,h₃,h₄,h₅,h₆,h₇,hu',hwc]
  refine ⟨mul_le_mul (Real.exp_le_exp.mpr he) ?_ ?_ (Real.exp_pos _).le,?_,?_⟩
  · apply add_le_add (le_refl _)
    rw [div_le_iff₀ hc']
    linarith
  · have := sub_nonneg.mpr hcw
    positivity
  · rw [show 1-d/w = (w-d)/w by rw [sub_div,div_self hw'.ne'], div_le_div_iff₀ hw' hk']
    linarith [mul_le_mul_of_nonneg_left hW hj'.le]
  · unfold B
    rw [mul_assoc k, ← mul_assoc (Real.exp _), ← Real.exp_add]
    have he' : 1 ≤ Real.exp (4*A+(30-2*A-2*h)) := Real.one_le_exp_iff.mpr (by linarith)
    exact le_mul_of_one_le_right hk'.le (one_le_mul_of_one_le_of_one_le he' (by linarith))

/-- The shift from the first rank to the short prefix costs at most a
single exponential in the window size, uniformly in the grid denominator. -/
theorem density {n : ℕ} {N w s A : ℝ}
    (hn : 0 < N) (hw : 0 ≤ w) (hs : s ≤ N) (hA : 0 ≤ A)
    (hn' : 0 < (n:ℝ)) (he : s = w-A*N/(n:ℝ)) :
    ((1-s/N)*(w/N))^(n-1) ≤ (1/4:ℝ)^(n-1)*Real.exp (2*A+1) := by
  have h₁ : 0 ≤ 1-s/N := sub_nonneg.mpr ((div_le_one hn).mpr hs)
  have h₂ : 1-s/N = 1+A/n-w/N := by rw [he]; field_simp; ring
  have h₃ : (1-s/N)*(w/N) ≤ 1/4 * Real.exp (2*A/n) := by
    calc
      _ ≤ 1/4 * (1+A/n)^2 := by
        rw [h₂]
        nlinarith [sq_nonneg ((1+A/n)-2*(w/N))]
      _ ≤ 1/4 * (Real.exp (A/n))^2 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _
      _ = _ := by rw [sq,← Real.exp_add]; congr 2; ring
  refine (pow_le_pow_left₀ (by positivity) h₃ (n-1)).trans ?_
  rw [mul_pow, ← Real.exp_natCast_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have h₄ : ((n-1 : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le _ _)
  calc
    _ ≤ (n:ℝ)*(2*A/n) := mul_le_mul_of_nonneg_right h₄ (by positivity)
    _ = 2*A := mul_div_cancel₀ _ hn'.ne'
    _ ≤ _ := by linarith

end ErdosAsymptotic.Window
