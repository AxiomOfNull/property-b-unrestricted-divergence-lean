import Barrier.LevelPrice

noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Real Arena
variable {n k U T R : ℕ} [NeZero (size n k)] {F E : Finset V} {r : V → ℕ}
    {s j j₀ lo hi t : ℕ} {g : ℝ}



variable {D : ℕ} [NeZero D] (M : System V (Fin D) I) {α : ℝ}

theorem step_four (s u : ℕ) :
    insidePrice M F r s s u 0 4 ≤ insidePrice M F r s s u 0 3 * (2*multiplier F r D s u) := by
  let w := width s u
  let a := boost*velocity r F/D
  have hw : 0 ≤ 1/w := by unfold w width; positivity
  have ha : 0 ≤ a := by unfold a boost velocity;positivity
  have hh : 4/w+a ≤ (3/w+a)*2 := by
    rw [div_eq_mul_one_div,div_eq_mul_one_div (3:ℝ)]
    linarith only [hw,ha]
  have hprod := prod_nonneg (s:=F) fun v _ => density_nn M s s v
  simp only [insidePrice,pow_zero,one_mul,Nat.cast_ofNat]
  refine le_trans (mul_le_mul_of_nonneg_left hh
    (mul_nonneg hprod (by positivity : 0 ≤ (multiplier F r D s u)^4))) ?_
  unfold w a
  exact le_of_eq (by ring)

def rebate (j₀ : ℕ) (α : ℝ) := 192*α*wide j₀

theorem fourth_rebate (h : Fits n k U T R) (hj : 1 ≤ j) (hu : j ≤ j₀) (ha : 0 ≤ α)
    (hf : velocity r F ≤ 2*n) (hl : (n:ℝ)/2 ≤ velocity r F)
    (N : System V (Fin (size n k)) I) (s : ℕ) :
    (fourthFrame s j (100*k) (48*α*n)).cost N F r ≤
      (ordinary s j (100*k)).cost N F r * rebate j₀ α := by
  have hn : (0:ℝ) < n := by exact_mod_cast h.pos
  have hv : 0 < velocity r F := lt_of_lt_of_le (by positivity) hl
  have hβ : 48*α*n/velocity r F ≤ 96*α := by
    rw [div_le_iff₀ hv]
    linarith only [mul_le_mul_of_nonneg_left hl ha]
  have ho := overhead_pos
  have hp := inside_nonneg N F r s s (s+1+j*(100*k)) 0 3
  simp only [Rows.Frame.cost,fourthFrame,ordinary,rebate]
  refine (mul_le_mul (step_four N _ _) (mul_le_mul_of_nonneg_left hβ ho.le)
    (by positivity) (by unfold multiplier width boost velocity at *;positivity)).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (front_bound h hj hu hf s).1 (by norm_num : (0:ℝ) ≤ 2)) hp)
    (by positivity : 0 ≤ overhead*(96*α))) ?_
  exact le_of_eq (by ring)

theorem zero_screen (δ : ℝ) (z : V → Bool) :
    screenWeight F E M.fresh 0 δ z = 1 := by
  simp [screenWeight,Sign.likelihood,biasPair,Sign.tilt,Sign.factor,Sign.shift,Sign.drift]

end Barrier.Factory
