import Barrier.GrowingTail

noncomputable section
namespace Barrier.Close
open Rows Factory Finset ErdosAsymptotic.Grid Real Restrict ShortCut Arena
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
    {S : Board V I} {q : Rates} {rows : Bool → Finset I} {c : Bool}
    {n k U T R t u w j s J l : ℕ} [NeZero (size n k)] {A η X B g : ℝ}

open Filter

/-- One polynomial can be absorbed for each of finitely many costs. -/
theorem absorb (C : ℝ) (d : ℕ) :
    ∀ᶠ J : ℕ in atTop, C*((J:ℝ)+1)^d ≤ exp (6*J) := by
  have ht := ((ramp d).mul_left C).tendsto_atTop_zero
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with J hJ
  have hh : C*(((J:ℝ)+1)^d * exp (-(J:ℝ)/20)) < 1 := hJ
  rw [← mul_assoc,neg_div,Real.exp_neg,← div_eq_mul_inv,div_lt_one (exp_pos _)] at hh
  exact hh.le.trans (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) J]))

theorem phase (P : ℕ → Prop) (hp : ∀ᶠ J in atTop, P J) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < n → ∃ J : ℕ, P J ∧ exp (60*(J:ℝ)) ≤ n ∧
      sqrt n ≤ exp (30*(J:ℝ)+30) := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 hp
  obtain ⟨N,hN⟩ := exists_nat_gt (exp (60*(m:ℝ)))
  refine ⟨N,fun n hn hn' => ?_⟩
  have h : (0:ℝ) < n := by exact_mod_cast hn'
  have hz : 60*(m:ℝ) ≤ log n := by
    rw [Real.le_log_iff_exp_le h]
    exact hN.le.trans (Nat.cast_le.mpr hn)
  have hl : (m:ℝ) ≤ log n/60 := by linarith only [hz]
  let J := ⌊log n/60⌋₊
  refine ⟨J,hm J (Nat.le_floor hl),?_,?_⟩
  · have ht : (J:ℝ) ≤ log n/60 := Nat.floor_le ((Nat.cast_nonneg _).trans hl)
    rw [← Real.le_log_iff_exp_le h]
    linarith
  have ht : log n/60 < (J:ℝ)+1 := Nat.lt_floor_add_one _
  rw [Real.sqrt_le_iff,pow_two,← Real.exp_add]
  exact ⟨(exp_pos _).le,(Real.log_le_iff_le_exp h).mp (by linarith)⟩

end Barrier.Close
