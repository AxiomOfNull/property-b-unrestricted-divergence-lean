import Barrier.ChooseClock

noncomputable section
namespace Barrier.Close
open Rows Factory Finset ErdosAsymptotic.Grid Real Restrict ShortCut Arena
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
    {S : Board V I} {q : Rates} {rows : Bool → Finset I} {c : Bool}
    {n k U T R t u w j s J l : ℕ} [NeZero (size n k)] {A η X B g : ℝ}

variable {H : ℝ} {b m : ℕ} (p : Ready A H b l m n J R)
include p

namespace Ready
theorem cheap {w x : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 127*((J:ℝ)+1))
    (hx : x ≤ -36*(J:ℝ)+1) : w * (A*sqrt n*exp x) ≤ allot := by
  have ha := p.pos
  refine (mul_le_mul hw' (mul_le_mul
    (mul_le_mul_of_nonneg_left p.upper ha.le) (Real.exp_le_exp.mpr hx)
      (exp_pos _).le (by positivity)) (by positivity) (by positivity)).trans ?_
  have he : exp (30*(J:ℝ)+30) * exp (-36*(J:ℝ)+1) = exp 31 / exp (6*J) := by
    rw [← Real.exp_add,← Real.exp_sub];congr 1;ring
  rw [mul_assoc A,he,allot]
  have hq := p.short
  field_simp
  rw [mul_comm (J:ℝ) 6]
  linarith only [hq]

theorem trend0 (k : ℕ) : trend n k (20*J) 0*n = -40*(J:ℝ) := by
  have hn := p.np
  unfold trend;push_cast;field_simp;ring

theorem earlyBound (fit : Fits n k (20*J) T R) :
    bulk A n (trend n k (20*J) (2*J*(100*k))*n) ≤ allot := by
  have hd := Deep.shift_eq fit (show 2*J*(100*k) = 0+2*J*(100*k) by omega)
    (u:=2*J) (w:=0)
  rw [p.trend0] at hd
  push_cast at hd
  unfold bulk
  rw [← one_mul (A * _ * _)]
  exact p.cheap zero_le_one (by linarith [Nat.cast_nonneg (α:=ℝ) J]) (by linarith)

theorem zeroBound (k : ℕ) :
    Deep.zeroCost A n k (20*J) (baseLen b l m) ≤ allot := by
  have h₀ : baseLen b l m ≤ J := by have := p.long;omega
  have hl : (baseLen b l m:ℝ) ≤ J := by exact_mod_cast h₀
  unfold Deep.zeroCost bulk
  rw [p.trend0]
  refine p.cheap (by positivity) ?_ ?_
  · push_cast;linarith only [hl,Nat.cast_nonneg (α:=ℝ) J]
  linarith only [Nat.cast_nonneg (α:=ℝ) J]

theorem rare_discount :
    (40*(R:ℝ)+36)*J ≤ slack J^2*n/(8*(R:ℝ)^2) := by
  have hr := p.nonzero
  have hl : (40*(R:ℝ)+36)*J ≤ (40*(R:ℝ)+36)*((J:ℝ)+1) := by
    gcongr;linarith
  refine hl.trans ?_
  unfold slack
  field_simp
  linarith only [p.rare]

theorem oddBound :
    oddCost n (20*J) R A (slack J) ≤ allot := by
  unfold oddCost
  rw [show ∀ a b c : ℝ, a*b*(5/2*c) = 5/2*(a*(b*c)) by intros;ring,
    ← Real.exp_add]
  refine p.cheap (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) J]) ?_
  push_cast;linarith only [p.rare_discount]

end Ready

end Barrier.Close
