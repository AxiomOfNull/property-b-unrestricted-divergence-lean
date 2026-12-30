import Barrier.OverlapV

noncomputable section
namespace Barrier.ShortCut
open Finset ErdosAsymptotic.Grid Real Plant
open scoped Classical
variable {V I C : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Rows Factory Restrict
variable (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R l : ℕ} [NeZero (size n k)] {a A η X B g : ℝ}



variable {s t : ℕ} {F : Finset V} {d : ℝ}


variable (h : Fits n k U T R) (hA : 0 < A) (hs : Pruned q S A n η X B g)
    (hc : ∀ b, ∀ i ∈ rows b, S.live b i) (hg : 0 ≤ g)
    (hsmall : 2*((U:ℝ)+T)*g ≤ 1)
    (hf : ∀ b, ∀ i ∈ rows b, |velocity (speed S.fresh R) (S.edge i)-n| ≤ g*n)
include h hA hs hc hg hsmall hf

def bulk (A : ℝ) (n : ℕ) (t : ℝ) := A*sqrt n*exp (t+1)

theorem upper_sum (ht : t ≤ span k U T) :
    let M := run n k U R S (rows c) (span k U T) 0
    ∑ j ∈ rows c, pr (filled M (S.edge j) t) ≤
      bulk A n (trend n k U t*n) := by
  intro M
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (row_sum S (rows c) hA h.pos hs (hc c))
    (exp_pos (trend n k U t*n+1)).le)
  rw [sum_mul]
  refine sum_le_sum fun j hj => (filled_cost _ _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_le_iff_le_add'.mp
    (abs_le.mp (close S (rows c) 0 h ht hg hsmall _ (hf _ j hj))).2)) (by positivity)

theorem lower_sum :
    let M := run n k U R S (rows c) (span k U T) 0
    ∑ i ∈ rows (!c), pr (above M (S.edge i) 0) ≤ bulk A n (2*U) := by
  intro M
  have hn : (0:ℝ) < n := by exact_mod_cast h.pos
  have he : trend n k U 0*n = -2*U := by simp [trend,div_mul_cancel₀ _ hn.ne']
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (row_sum S (rows (!c)) hA h.pos hs (hc (!c)))
    (exp_pos (2*U+1)).le)
  rw [sum_mul]
  refine sum_le_sum fun i hi => (above_cost _ _ _).trans ?_
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  linarith only [he,(abs_le.mp (close S (rows c) 0 h (Nat.zero_le _) hg hsmall _ (hf _ i hi))).1]

end Barrier.ShortCut
