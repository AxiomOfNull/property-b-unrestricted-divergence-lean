import Barrier.AllAxes
noncomputable section
namespace Barrier
open ErdosAsymptotic.Grid

theorem four_sq (a b c d : ℝ) :
    (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  linarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),
    sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]

variable {T : Type} [Fintype T]
def excess (F : T → ℝ) (G : T → Prop) (M : ℝ) (w : T) :=
  bit (G w ∧ M < F w) * (F w)^2

/-- On permitted words compare true density to the projection of the
*full* density. Exceptional words in a retained cell cost first moment
only. This is essential for repeated points. -/
theorem unclip (π₀ : Law T) (W : T → Law T)
    (hW : ∀ f, π₀.avg (fun w => (W w).avg f) = π₀.avg f)
    (F : T → ℝ) (G R : T → Prop) {M C : ℝ} (hM : 0 < M) (hC : 0 ≤ C)
    (hF : ∀ w, 0 ≤ F w)
    (hgood : ∀ w, G w → (W w).avg F ≤ C)
    (hs : ∀ w, G w → ∀ t, (W w).p t ≠ 0 → ¬ G t → R t) :
    π₀.avg (fun w => bit (G w) * (F w - (W w).avg F)^2) ≤
    4*(2*π₀.avg (excess F G M) +
      π₀.avg (fun w => (W w).avg (fun t => (min (F w) M - min (F t) M)^2)) +
      C*π₀.avg (fun t => bit (R t) * F t)) := by
  let D w := bit (R w) * F w
  let B w := excess F G M w
  let A w := min (F w) M
  have hn w : 0 ≤ A w := le_min (hF w) hM.le
  have hd w : 0 ≤ D w := mul_nonneg (bit_nn _) (hF _)
  have hB w : 0 ≤ B w := mul_nonneg (bit_nn _) (sq_nonneg _)
  have hsq (w) (hw : G w) : (F w - A w)^2 ≤ B w := by
    unfold B excess A
    by_cases h : M < F w
    · rw [min_eq_right h.le,bit_pos (And.intro hw h),one_mul]
      nlinarith
    · rw [min_eq_left (le_of_not_gt h),sub_self,zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (bit_nn _) (sq_nonneg _)
  have pt (w) : bit (G w)*(F w - (W w).avg F)^2 ≤
      4*(B w + (W w).avg B + (W w).avg (fun t => (A w - A t)^2) + C*(W w).avg D) := by
    by_cases hw : G w
    case neg =>
      rw [bit_neg hw,zero_mul]
      exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg
        (add_nonneg (hB _) (Law.nonneg _ hB)) (Law.nonneg _ (fun _ => sq_nonneg _)))
        (mul_nonneg hC (Law.nonneg _ hd)))
    rw [bit_pos hw,one_mul]
    let U t := bit (G t)*(F t - A t)
    let V t := bit (¬G t)*(F t - A t)
    have e (t) : A t + U t + V t = F t := by
      unfold U V
      by_cases h : G t
      · rw [bit_pos h,bit_neg (not_not.mpr h)]; ring
      · rw [bit_neg h,bit_pos h]; ring
    have hv : (W w).avg V ≤ (W w).avg D := by
      refine Finset.sum_le_sum fun t _ => ?_
      by_cases ht : (W w).p t = 0
      · rw [ht,zero_mul,zero_mul]
      refine mul_le_mul_of_nonneg_left ?_ ((W w).nn t)
      by_cases hg : G t
      · unfold V; rw [bit_neg (not_not.mpr hg),zero_mul]; exact hd _
      · unfold V D
        rw [bit_pos hg,bit_pos (hs w hw t ht hg),one_mul,one_mul]
        exact sub_le_self _ (hn _)
    have hD : (W w).avg D ≤ C :=
      ((W w).mono (g := F) fun t => mul_le_of_le_one_left (hF _) (by
        unfold bit; split <;> norm_num)).trans (hgood w hw)
    have hv' : (W w).avg V ^ 2 ≤ C*(W w).avg D := by
      have hn' : 0 ≤ (W w).avg V := Law.nonneg _ fun t =>
        mul_nonneg (bit_nn _) (sub_nonneg.mpr (min_le_left _ _))
      rw [sq]
      exact mul_le_mul (hv.trans hD) hv hn' hC
    have hu : (W w).avg U ^ 2 ≤ (W w).avg B := by
      refine ((W w).sq_avg U).trans ((W w).mono fun t => ?_)
      unfold U
      by_cases ht : G t
      · rw [bit_pos ht,one_mul]; exact hsq t ht
      · rw [bit_neg ht,zero_mul]; simpa using hB t
    have hx : F w - (W w).avg F = (F w - A w) + (-(W w).avg U) +
        (W w).avg (fun t => A w - A t) + (-(W w).avg V) := by
      have e' := congrArg (W w).avg (funext e)
      simp only [Law.add] at e'
      rw [Law.sub,Law.const]
      linarith
    rw [hx]
    refine (four_sq _ _ _ _).trans ?_
    rw [neg_sq,neg_sq]
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add
      (hsq w hw) hu) ((W w).sq_avg _)) hv') (by norm_num)
  have h := π₀.mono pt
  simp only [Law.mul,Law.add,hW] at h
  refine h.trans_eq ?_
  change 4*(π₀.avg B + π₀.avg B + _ + _) = 4*(2*π₀.avg B + _ + _)
  rw [two_mul]

end Barrier
