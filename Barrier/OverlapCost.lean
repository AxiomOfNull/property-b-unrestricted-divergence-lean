import Barrier.JointClock

noncomputable section
namespace Barrier.Close
open Rows Factory Finset ErdosAsymptotic.Grid Real Restrict ShortCut Arena
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
    {S : Board V I} {q : Rates} {rows : Bool → Finset I} {c : Bool}
    {n k U T R t u w j s J l : ℕ} [NeZero (size n k)] {A η X B g : ℝ}

theorem broad_identity (hn : 0 < n) (A : ℝ) (U Z R : ℕ) :
    broadCost A n U Z R =
      ((3*lengthCost (U+Z)*R)^2*A^2*exp (2*(U:ℝ)+1+(2*(Z:ℝ)+1))) / n := by
  unfold broadCost strip bulk
  rw [mul_mul_mul_comm (A*sqrt n),← Real.exp_add,← pow_two,mul_pow A,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp

variable {H : ℝ} {b m : ℕ} (p : Ready A H b l m n J R)
include p

theorem Ready.broadBound :
    broadCost A n (20*J) (extend (baseLen b l m) J) R ≤ allot := by
  let U := 20*J
  let Z := extend (baseLen b l m) J
  have hx : 3*lengthCost (U+Z)*R ≤ 225*(R:ℝ)*((J:ℝ)+1) := by
    unfold U Z lengthCost;push_cast
    linarith only [mul_le_mul_of_nonneg_right p.upper_cast p.rpos.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) J) p.rpos.le,p.rpos]
  have he : exp (2*(U:ℝ)+1+(2*(Z:ℝ)+1)) ≤ exp 2 * exp (48*(J:ℝ)) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    unfold U Z;push_cast;linarith only [p.upper_cast]
  rw [broad_identity p.np,allot,div_le_div_iff₀ p.npos (by norm_num),one_mul]
  have hc := mul_le_mul (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by unfold lengthCost;positivity) hx 2) (sq_nonneg A))
    he (exp_pos _).le (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_right hc (by norm_num)) ?_
  calc
    _ = (1024*(225*(R:ℝ))^2*A^2*exp 2*((J:ℝ)+1)^2)*exp (48*(J:ℝ)) := by ring
    _ ≤ exp (6*(J:ℝ)) * exp (48*(J:ℝ)) :=
      mul_le_mul_of_nonneg_right p.broad (exp_pos _).le
    _ ≤ exp (60*(J:ℝ)) := by
      rw [← Real.exp_add,Real.exp_le_exp];linarith [Nat.cast_nonneg (α:=ℝ) J]
    _ ≤ _ := p.lower

theorem Ready.tieBound (S : Board V I)
    (hk : 0 < k) (ht : Fintype.card V*(∑ v, speed S.fresh R v) ≤ k) :
    tiePrice S n k R ≤ allot := by
  have hd : (0:ℝ) < size n k := by unfold size;have := p.np;positivity
  unfold tiePrice allot
  rw [div_le_div_iff₀ hd (by norm_num),one_mul]
  have hy : (Fintype.card V:ℝ)*(∑ v, (speed S.fresh R v:ℝ)) ≤ k := by exact_mod_cast ht
  unfold size;push_cast
  linarith only [hy,mul_le_mul_of_nonneg_left p.minimum (Nat.cast_nonneg (α:=ℝ) k),
    Nat.cast_nonneg (α:=ℝ) k]

end Barrier.Close
