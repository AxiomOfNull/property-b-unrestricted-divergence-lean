import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! One-bit comparison for arbitrary bias, and its tensorization (Section 12).
Functionals I, O, J model the two marginal means and the joint mean.
Tensorization only requires monotonicity for the outside joint mean. -/
noncomputable section
namespace ContactEstimates
def InMean (r : ℝ) (f : Bool → ℝ) := (1+r)/2*f true + (1-r)/2*f false
def OutMean (r : ℝ) (u : Bool → ℝ) :=
  (1+r)/2*((3*u true+u false)/4) + (1-r)/2*((u true+3*u false)/4)
def BitLaw (r : ℝ) (h : Bool → Bool → ℝ) :=
  (1+r)/2*((3*h true true+h true false)/4) +
  (1-r)/2*((h false true+3*h false false)/4)

def Comparison {X Y : Type*} (I : (X → ℝ) → ℝ) (O : (Y → ℝ) → ℝ)
    (J : (X → Y → ℝ) → ℝ) : Prop :=
  ∀ (f : X → ℝ) (u : Y → ℝ),
    (I f)^2 * (O u)^2 ≤ J (fun x y => f x ^ 2 * u y ^ 2)

theorem determinant (r a t : ℝ) (hr : r ^ 2 ≤ 1) :
    (a + r*t/2)^2 * ((1+r)/2 * (a^2+t^2-a*t) + (1-r)/2 * (a^2+t^2+a*t)) ≤
      (a^2+t^2+a*t) * (a^2+t^2-a*t) := by
  apply sub_nonneg.mp
  have hh : 0 ≤ 1 - r^2/4 := by linarith
  calc
    0 ≤ t^2 * ((1-r^2/4)*(t-r*a/2)^2 + (1/2+r^2/16)*r^2*a^2) := by positivity
    _ = _ := by ring

theorem one_bit (r : ℝ) (hr : r ^ 2 ≤ 1) :
    Comparison (InMean r) (OutMean r) (BitLaw r) := by
  intro f u
  let a := (u true + u false)/2
  let t := (u true - u false)/2
  let P := a^2+t^2+a*t
  let Q := a^2+t^2-a*t
  let B := a+r*t/2
  let p := (1+r)/2
  let q := (1-r)/2
  let Z := p * (f true)^2 * P + q * (f false)^2 * Q
  have hZ : BitLaw r (fun x y => f x ^ 2 * u y ^ 2) = Z := by
    unfold BitLaw Z P Q p q a t
    ring
  have hB : OutMean r u = B := by unfold OutMean B a t; ring
  rw [hZ, hB]
  change (p * f true + q * f false)^2 * B^2 ≤ Z
  by_cases hz : a^2+t^2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg t]
    have ht : t = 0 := by nlinarith [sq_nonneg a]
    simp [Z, P, Q, B, ha, ht]
  have hs : 0 < a^2+t^2 := lt_of_le_of_ne (by positivity) (Ne.symm hz)
  have hP : 0 < P := by unfold P; nlinarith [sq_nonneg (a+t)]
  have hQ : 0 < Q := by unfold Q; nlinarith [sq_nonneg (a-t)]
  have hp : 0 ≤ p := by unfold p; nlinarith [sq_nonneg (r+1)]
  have hq : 0 ≤ q := by unfold q; nlinarith [sq_nonneg (r-1)]
  have hnZ : 0 ≤ Z := by unfold Z; positivity
  have hd : 0 ≤ P*Q-B^2*(p*Q+q*P) := sub_nonneg.mpr (determinant r a t hr)
  apply le_of_mul_le_mul_left _ (mul_pos hP hQ)
  apply sub_nonneg.mp
  calc
    0 ≤ Z*(P*Q-B^2*(p*Q+q*P)) + B^2*p*q*(f true*P-f false*Q)^2 :=
      add_nonneg (mul_nonneg hnZ hd) (by positivity)
    _ = _ := by unfold Z; ring

theorem tensor {X Y V W : Type*}
    {I : (X → ℝ) → ℝ} {O : (Y → ℝ) → ℝ} {J : (X → Y → ℝ) → ℝ}
    {I' : (V → ℝ) → ℝ} {O' : (W → ℝ) → ℝ} {J' : (V → W → ℝ) → ℝ}
    (h : Comparison I O J) (h' : Comparison I' O' J')
    (hm : ∀ (a b : V → W → ℝ), (∀ v w, a v w ≤ b v w) → J' a ≤ J' b) :
    Comparison (fun f : V × X → ℝ => I' fun v => I fun x => f (v,x))
      (fun u : W × Y → ℝ => O' fun w => O fun y => u (w,y))
      (fun k => J' fun v w => J fun x y => k (v,x) (w,y)) := by
  intro f u
  refine (h' (fun v => I fun x => f (v,x)) (fun w => O fun y => u (w,y))).trans ?_
  exact hm _ _ (fun v w => h (fun x => f (v,x)) (fun y => u (w,y)))

theorem bit_mono (r : ℝ) (hr : r ^ 2 ≤ 1)
    (a b : Bool → Bool → ℝ) (h : ∀ x y, a x y ≤ b x y) :
    BitLaw r a ≤ BitLaw r b := by
  have hp : 0 ≤ (1+r)/2 := by nlinarith [sq_nonneg (r+1)]
  have hq : 0 ≤ (1-r)/2 := by nlinarith [sq_nonneg (r-1)]
  unfold BitLaw
  exact add_le_add
    (mul_le_mul_of_nonneg_left (by linarith [h true true,h true false]) hp)
    (mul_le_mul_of_nonneg_left (by linarith [h false true,h false false]) hq)

theorem add_bit {X Y : Type*}
    {I : (X → ℝ) → ℝ} {O : (Y → ℝ) → ℝ} {J : (X → Y → ℝ) → ℝ}
    (h : Comparison I O J) (r : ℝ) (hr : r ^ 2 ≤ 1) :
    Comparison (fun f : Bool × X → ℝ => InMean r fun v => I fun x => f (v,x))
      (fun u : Bool × Y → ℝ => OutMean r fun w => O fun y => u (w,y))
      (fun k => BitLaw r fun v w => J fun x y => k (v,x) (w,y)) :=
  tensor h (one_bit r hr) (bit_mono r hr)

#print axioms bit_mono
#print axioms add_bit
#print axioms determinant
#print axioms one_bit
#print axioms tensor
end ContactEstimates
