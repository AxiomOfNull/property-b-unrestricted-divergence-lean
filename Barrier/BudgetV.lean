import Barrier.VariableCost

noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid Restrict Real Arena
open scoped Classical
variable {V I W : Type} [DecidableEq V] [Fintype V] [Fintype I] [Fintype W]

variable (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R j₀ lo hi : ℕ} [NeZero (size n k)]
    {A K α m g η X B p d ε : ℝ}

open Sign Plant Series

theorem small_multiple (L : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ x : ℝ, 0 < x ∧ x ≤ b ∧ L*x ≤ 1/32 := by
  let x := min b (1/32/(|L|+1))
  have hx : 0 < x := by unfold x;positivity
  exact ⟨x,hx,min_le_left _ _,le_trans (mul_le_mul_of_nonneg_right
    ((le_abs_self L).trans (le_add_of_nonneg_right zero_le_one)) hx.le)
    ((le_div_iff₀' (by positivity : 0 < |L|+1)).mp (min_le_right _ _))⟩

theorem enough_exists (hd : 0 < d) (A : ℝ) (j₀ : ℕ) : ∃ K, 0 < K ∧ Enough A K d j₀ := by
  let P := scaleCost A (j₀+1)
  let E := energyCap (d^2) d
  let J := max (P^2*E) (d⁻¹^2*E)
  let L := max (P*160/d) P
  let K := max 1 (max J L)
  have h₁ : J ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : L ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨K,zero_lt_one.trans_le (le_max_left _ _),
    (le_max_left _ _).trans h₁,(le_max_right _ _).trans h₁,
    (div_le_iff₀ hd).mp ((le_max_left _ _).trans h₂),(le_max_right _ _).trans h₂⟩

theorem budget (hs : Pruned q S A n η X B g) (ha : 0 < α)
    (hx : 0 < X) (hb : 0 < B) (he : (exp (-α*X)+X/B)/η < ε)
    (hv : coefficient A j₀*variableCost α*ε ≤ 1/32)
    (hr : coefficient A j₀*192*wide j₀*161*α ≤ 1/32)
    (hd : coefficient A j₀*noiseCost*164*d ≤ 1/32) :
    loadBound q A α d X B j₀ + 1/16 ≤ 1/4 := by
  have hh := mul_le_mul_of_nonneg_left (varying_cap S q hs ha hx hb he) (coefficient_nn A j₀)
  rw [← mul_assoc _ (variableCost _) _] at hh
  unfold loadBound rebate
  linarith only [hh,hv,hr,hd]

end Barrier.Factory
