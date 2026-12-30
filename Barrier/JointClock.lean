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

theorem npos : (0:ℝ) < n := by exact_mod_cast p.np

theorem rpos : (0:ℝ) < R := by exact_mod_cast p.nonzero

theorem enough : baseLen b l m ≤ J := by have := p.long;omega

theorem upper_end : extend (baseLen b l m) J ≤ 4*J := by
  unfold extend;have := p.enough;omega

theorem upper_cast : (extend (baseLen b l m) J:ℝ) ≤ 4*J := by exact_mod_cast p.upper_end

theorem narrow_end : 1000*(20*J+extend (baseLen b l m) J+1)*R ≤ n := by
  have hh : 25000*R*(J+1) ≤ n := by exact_mod_cast p.narrow
  rw [Nat.mul_right_comm] at hh
  exact le_trans (Nat.mul_le_mul_right _ (by have := p.upper_end;omega)) hh

theorem fits (hk : 0 < k) (ht : T ≤ extend (baseLen b l m) J) :
    Fits n k (20*J) T R := by
  refine ⟨p.np,hk,p.nonzero,?_,?_⟩ <;>
    exact (Nat.mul_le_mul_right _ (by omega)).trans p.narrow_end

theorem small : 2*((↑(20*J:ℕ):ℝ)+extend (baseLen b l m) J)*slack J ≤ 1 := by
  unfold slack
  rw [← mul_div_assoc,mul_one,div_le_one (by positivity)]
  push_cast
  linarith only [p.upper_cast,Nat.cast_nonneg (α:=ℝ) J]

theorem smallH : 2*slack J*n ≤ n/H := by
  have hx : 0 < H := by linarith [p.high]
  have hb : 2*slack J ≤ 1/H := by
    unfold slack
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) hx]
    linarith only [p.large,Nat.cast_nonneg (α:=ℝ) J]
  simpa only [one_div,div_eq_inv_mul,mul_one] using mul_le_mul_of_nonneg_right hb p.npos.le

theorem linear : 25000*((J:ℝ)+1) ≤ n := by
  have hr : 1 ≤ (R:ℝ) := by exact_mod_cast p.nonzero
  exact le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hr)
    (by positivity)) p.narrow

theorem radial :
    |Factory.radius n (20*J) (baseLen b l m)| ≤ 1/200 ∧
      800*(Factory.radius n (20*J) (baseLen b l m))^2*n ≤ 1 := by
  let a := 2*((↑(20*J:ℕ):ℝ)+baseLen b l m)
  have hl : (baseLen b l m:ℝ) ≤ J := by exact_mod_cast p.enough
  have ha : a ≤ 48*((J:ℝ)+1) := by
    unfold a;push_cast;linarith only [hl,Nat.cast_nonneg (α:=ℝ) J]
  have hn := p.npos
  change |a/n| ≤ _ ∧ 800*(a/n)^2*n ≤ 1
  have hp : 0 ≤ a := by unfold a;positivity
  constructor
  · rw [abs_of_nonneg (by positivity),div_le_div_iff₀ hn (by norm_num)]
    linarith only [ha,p.linear,Nat.cast_nonneg (α:=ℝ) J]
  have ht := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp ha 2)
    (by norm_num : (0:ℝ) ≤ 800))
  field_simp
  linarith only [ht,p.radius]

theorem strip_small : 3*strip n (20*J) (extend (baseLen b l m) J) R ≤ 1 := by
  unfold strip lengthCost
  rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_one p.npos]
  push_cast
  linarith only [p.narrow,mul_le_mul_of_nonneg_right p.upper_cast p.rpos.le,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) J) p.rpos.le,p.rpos]
end Ready

omit p in
theorem slack_bounds (J : ℕ) : 0 < slack J ∧ slack J ≤ 1/1000 := by
  unfold slack
  refine ⟨by positivity,one_div_le_one_div_of_le (by norm_num) ?_⟩
  linarith [Nat.cast_nonneg (α:=ℝ) J]

end Barrier.Close
