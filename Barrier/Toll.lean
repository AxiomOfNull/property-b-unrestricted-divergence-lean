import Barrier.FewTails

noncomputable section
namespace Barrier.ShortCut
open Finset ErdosAsymptotic.Grid Real Plant
open scoped Classical
variable {V I C : Type} [DecidableEq V] [Fintype V] [Fintype C]

open Rows
variable {D L t s : ℕ} [NeZero D] (M : System V (Fin D) I) {a n : ℝ}

variable (r : V → ℕ) (F : Finset V) {d L₀ : ℝ}


theorem toll_nn (ha : 0 < a) (hd : 0 < d) (P : Prop) :
    0 ≤ toll a L₀ d P := add_nonneg (by positivity) (mul_nonneg (bit_nn _) (by positivity))

theorem toll_bounds {u : ℝ} (P : Prop) (ha : 0 < a) (hn : 0 < n) (hd : 20*a < d)
    (hu : 0 ≤ u) (hu' : u ≤ 2*n) (he : ¬ P → u ≤ 20*a*n) :
    (L₀/n*u)^2 ≤ toll a L₀ d P / n * u ∧
      (d*n ≤ u → 1 ≤ toll a L₀ d P / n * u) := by
  have hd' : 0 < d := by linarith
  have h₁ : (L₀/n*u)^2 = (L₀^2*(u/n))/n*u := by field_simp
  have h₂ : L₀^2*(u/n) ≤ toll a L₀ d P := by
    unfold toll
    by_cases h : P
    · rw [bit_pos h,one_mul]
      have h₃ := (div_le_iff₀ hn).mpr hu'
      linarith only [mul_le_mul_of_nonneg_left h₃ (sq_nonneg L₀),
        show 0 ≤ 20*a*L₀^2 by positivity,show 0 ≤ 1/d by positivity]
    rw [bit_neg h,zero_mul,add_zero,mul_comm (20*a)]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hn).mpr (he h)) (sq_nonneg _)
  rw [h₁]
  refine ⟨mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h₂ hn.le) hu,fun h => ?_⟩
  have hp : P := by
    by_contra hh
    exact (mul_lt_mul_of_pos_right hd hn).not_ge (h.trans (he hh))
  calc
    (1:ℝ) = 1/d/n*(d*n) := by field_simp
    _ ≤ _ := by
      refine mul_le_mul (div_le_div_of_nonneg_right ?_ hn.le) h (by positivity)
        (div_nonneg (toll_nn ha hd' P) hn.le)
      rw [toll,bit_pos hp,one_mul]
      exact le_add_of_nonneg_of_le (by positivity) (le_add_of_nonneg_left (by positivity))

end Barrier.ShortCut
