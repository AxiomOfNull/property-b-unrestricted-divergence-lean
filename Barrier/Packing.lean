import Barrier.Refresh

noncomputable section
namespace Barrier.Pack
open Finset Real Function

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I]
    (p : Law X) (q : Law Y) (g : X → Y → ℝ)

def Cut (ζ : ℝ) := ∀ (a : X → ℝ) (b : Y → ℝ) (A B : ℝ),
  (∀ x, 0 ≤ a x ∧ a x ≤ A) → (∀ y, 0 ≤ b y ∧ b y ≤ B) →
    p.avg (fun x => q.avg (fun y => g x y * (a x * b y))) ≤ ζ*A*B

def W (T : Finset (I × I)) (u : I → X) (v : I → Y) :=
  ∑ e ∈ T, g (u e.1) (v e.2)

omit [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y] in
theorem W_le (hg : ∀ x y, |g x y| ≤ 1) (T : Finset (I × I)) (u v) :
    W g T u v ≤ (T.card : ℝ) := by
  simpa only [W,sum_const,nsmul_eq_mul,mul_one] using
    sum_le_sum (s := T) (fun e _ => (le_abs_self _).trans (hg (u e.1) (v e.2)))

omit [Fintype I] [Fintype X] [Fintype Y] in
theorem split (i j : I) (T : Finset (I × I)) (he : (i,j) ∉ T)
    (u : I → X) (v : I → Y) (x y) :
    W g T (update u i x) (update v j y) =
    W g (T.filter (fun e => e.1 = i)) (update u i x) v +
    W g (T.filter (fun e => e.1 ≠ i)) u (update v j y) := by
  unfold W
  conv_lhs => rw [← sum_filter_add_sum_filter_not T (fun e => e.1 = i)]
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_)
  · intro e h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    have hh : e.2 ≠ j := fun hj => he ((Prod.ext h₂ hj : e = (i,j)) ▸ h₁)
    simp [hh]
  · intro e h
    simp [(mem_filter.mp h).2]

omit [Fintype I] in
theorem cut_insert {ζ t : ℝ} (hg : ∀ x y, |g x y| ≤ 1) (hc : Cut p q g ζ)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (i j : I) (T : Finset (I × I)) (he : (i,j) ∉ T)
    (u : I → X) (v : I → Y) :
    p.avg (fun x => q.avg (fun y => g x y * exp (t *
      W g T (update u i x) (update v j y)))) ≤ ζ*exp T.card*exp T.card := by
  have h (S : Finset (I × I)) (hs : S ⊆ T) (a b) :
      0 ≤ exp (t * W g S a b) ∧ exp (t * W g S a b) ≤ exp T.card := by
    refine ⟨(exp_pos _).le, exp_le_exp.mpr ?_⟩
    exact (mul_le_mul_of_nonneg_left (W_le g hg _ _ _) ht).trans
      ((mul_le_of_le_one_left (by positivity) ht').trans (Nat.cast_le.mpr (card_le_card hs)))
  simp_rw [split g i j T he,mul_add,exp_add]
  exact hc _ _ _ _ (fun _ => h _ (filter_subset _ _) _ _) (fun _ => h _ (filter_subset _ _) _ _)

theorem quadratic {r : ℝ} (h : r ≤ 1/2) : exp r ≤ 1 + r + 2*r^2 := by
  have he : (1-r)*exp r ≤ 1 := by
    have h' := Real.add_one_le_exp (-r)
    rw [exp_neg] at h'
    have hh := mul_le_mul_of_nonneg_right h' (exp_pos r).le
    rw [inv_mul_cancel₀ (exp_pos r).ne'] at hh
    linarith
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 1-r)
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg r)]

end Barrier.Pack
