import Barrier.Horizon

noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Real Arena
variable {n k U T R : ℕ} [NeZero (size n k)] {F E : Finset V} {r : V → ℕ}
    {s j j₀ lo hi t : ℕ} {g : ℝ}


def wide (j₀ : ℕ) := 400*((j₀:ℝ)+1)

theorem width_window (h : Fits n k U T R) (hj : 1 ≤ j) (hu : j ≤ j₀) :
    ((100*k:ℕ):ℝ) ≤ width s (s+1+j*(100*k)) ∧
    width s (s+1+j*(100*k)) ≤ ((j₀:ℝ)+1)*((100*k:ℕ):ℝ) := by
  have hh : 1 ≤ 100*k := Nat.mul_pos (by decide) h.fine
  unfold width;norm_cast
  have he := Nat.mul_le_mul_right (100*k) hj
  have he' := Nat.mul_le_mul_right (100*k) hu
  rw [Nat.add_mul,one_mul]
  omega

theorem front_bound (h : Fits n k U T R) (hj : 1 ≤ j) (hu : j ≤ j₀)
    (hf : velocity r F ≤ 2*n) (s : ℕ) :
    multiplier F r (size n k) s (s+1+j*(100*k)) ≤ wide j₀ ∧
    front F (size n k) r s (s+1+j*(100*k)) * (size n k:ℝ) ≤
      (wide j₀)^3 * (403*n) * overhead := by
  let w := width s (s+1+j*(100*k))
  have hd : (0:ℝ) < size n k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  obtain ⟨hl,hb⟩ := width_window (s:=s) h hj hu
  have hw : 0 < w := lt_of_lt_of_le (by have := h.fine;positivity) hl
  have hm : multiplier F r (size n k) s (s+1+j*(100*k)) ≤ wide j₀ := by
    rw [multiplier,div_le_iff₀ hd]
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hb boost_pos.le) hf
      (by unfold velocity;positivity) (by have := boost_pos;positivity)) ?_
    unfold wide boost size
    push_cast;exact le_of_eq (by ring)
  have hh : (3/w+boost*velocity r F/size n k)*(size n k:ℝ) ≤ 403*n := by
    rw [add_mul,div_mul_cancel₀ _ hd.ne',div_mul_eq_mul_div]
    have h₁ : 3*(size n k:ℝ)/w ≤ 3*n := by
      rw [div_le_iff₀ hw]
      unfold w size
      push_cast at *
      nlinarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) n)]
    unfold boost
    linarith
  refine ⟨hm,?_⟩
  unfold front
  rw [mul_right_comm _ overhead,mul_assoc (_ ^ (3:ℕ)) _ (size n k:ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀
    (by unfold multiplier velocity boost width;positivity) hm _) hh
    (by have := boost_pos;unfold velocity;positivity) (by unfold wide;positivity)) overhead_pos.le

end Barrier.Factory
