import Barrier.LogPhase

noncomputable section
namespace Barrier.Close
open Rows Factory Finset ErdosAsymptotic.Grid Real Restrict ShortCut Arena
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
    {S : Board V I} {q : Rates} {rows : Bool → Finset I} {c : Bool}
    {n k U T R t u w j s J l : ℕ} [NeZero (size n k)] {A η X B g : ℝ}

open Filter

def baseLen (b l m : ℕ) := b+(l+1)+m
def extend (T J : ℕ) := T+3*J
def slack (J : ℕ) : ℝ := 1/(1000*((J:ℝ)+1))
def allot : ℝ := 1/1024

structure Ready (A H : ℝ) (b l m n J R : ℕ) : Prop where
  pos : 0 < A
  high : 1 ≤ H
  nonzero : 0 < R
  np : 0 < n
  long : baseLen b l m + 4*m + 1 ≤ J
  large : H ≤ J
  lower : exp (60*(J:ℝ)) ≤ n
  upper : sqrt n ≤ exp (30*(J:ℝ)+30)
  minimum : 1024 ≤ (n:ℝ)
  narrow : 25000*(R:ℝ)*((J:ℝ)+1) ≤ n
  radius : 800*48^2*((J:ℝ)+1)^2 ≤ n
  rare : 8*(R:ℝ)^2*1000^2*(40*R+36)*((J:ℝ)+1)^3 ≤ n
  short : 1024*127*A*exp 31*((J:ℝ)+1) ≤ exp (6*J)
  broad : 1024*(225*(R:ℝ))^2*A^2*exp 2*((J:ℝ)+1)^2 ≤ exp (6*J)

variable {H : ℝ} {b m : ℕ}

theorem choose_clock (hA : 0 < A) (hH : 1 ≤ H) (hr : 0 < R) (b l m : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < n → ∃ J, Ready A H b l m n J R := by
  obtain ⟨L,hL⟩ := exists_nat_gt H
  let P (J : ℕ) := ∀ n : ℕ, 0 < n → exp (60*(J:ℝ)) ≤ n →
    sqrt n ≤ exp (30*(J:ℝ)+30) → Ready A H b l m n J R
  have he : ∀ᶠ J in atTop, P J := by
    filter_upwards [eventually_ge_atTop (baseLen b l m+4*m+1),
      eventually_ge_atTop L,absorb 1024 0,absorb (25000*R) 1,absorb (800*48^2) 2,
      absorb (8*(R:ℝ)^2*1000^2*(40*R+36)) 3,absorb (1024*127*A*exp 31) 1,
      absorb (1024*(225*(R:ℝ))^2*A^2*exp 2) 2] with J hj ht h₀ h₁ h₂ h₃ h₄ h₅
    intro n hn hl hu
    have hh : exp (6*(J:ℝ)) ≤ n :=
      le_trans (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) J])) hl
    rw [pow_zero,mul_one] at h₀
    rw [pow_one] at h₁ h₄
    exact ⟨hA,hH,hr,hn,hj,hL.le.trans (Nat.cast_le.mpr ht),hl,hu,
      h₀.trans hh,h₁.trans hh,h₂.trans hh,h₃.trans hh,h₄,h₅⟩
  obtain ⟨N,hN⟩ := phase P he
  refine ⟨N,fun n hn hn' => ?_⟩
  obtain ⟨J,hJ,hl,hu⟩ := hN n hn hn'
  exact ⟨J,hJ n hn' hl hu⟩

end Barrier.Close
