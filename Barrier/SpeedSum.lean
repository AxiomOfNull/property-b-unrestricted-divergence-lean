import Barrier.Warning

noncomputable section
namespace Barrier.ShortCut
open Finset ErdosAsymptotic.Grid Real Plant
open scoped Classical
variable {V I C : Type} [DecidableEq V] [Fintype V] [Fintype C]

open Rows
variable {D L t s : ℕ} [NeZero D] (M : System V (Fin D) I) {a n : ℝ}

variable (r : V → ℕ) (F : Finset V) {d L₀ : ℝ}


def filled (Z : Finset V) (t : ℕ) (x : V → Fin D) := ∀ v ∈ Z, arrived M t x v

theorem filled_cost (Z : Finset V) (t : ℕ) :
    pr (filled M Z t) ≤ (1/2:ℝ)^Z.card * exp (∑ v ∈ Z, Rows.delta M t v) := by
  unfold filled arrived
  rw [all_pr Z (fun v u => M.time v u ≤ t)]
  exact envelope _ _ _ (fun v _ => by unfold Rows.delta;linarith)

theorem speed_sum (t : ℕ) :
    E (fun x => velocity r (tails M F t x)) ≤
      ∑ y ∈ pairs M F, (r y.1:ℝ)*pr (filled M (resid M F y) t) := by
  let w x (y : V × I) := (r y.1:ℝ)*bit (filled M (resid M F y) t x)
  have hh (x : V → Fin D) : velocity r (tails M F t x) ≤ ∑ y ∈ pairs M F, w x y := by
    let f v i := if contact M F v i then w x (v,i) else 0
    have nn (v i) : 0 ≤ f v i := by
      unfold f w;split
      · exact mul_nonneg (Nat.cast_nonneg _) (bit_nn _)
      exact le_rfl
    rw [pairs,sum_filter,sum_product]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun v => ∑ i ∈ M.rows, f v i)
      (tails_sub M F (t:=t) x) (fun v _ _ => sum_nonneg fun i _ => nn v i))
    refine sum_le_sum fun v hv => ?_
    obtain ⟨_,i,hi,hc,hr⟩ := mem_filter.mp hv
    have hu : filled M (resid M F (v,i)) t x := fun u hu =>
      hr u (mem_sdiff.mp hu).1 (mem_sdiff.mp hu).2
    refine le_trans ?_ (single_le_sum (f:=f v) (fun j _ => nn v j) hi)
    simp [f,hc,w,bit_pos hu]
  refine (E_mono hh).trans_eq ?_
  rw [E_sum _ w]
  exact sum_congr rfl fun y _ => exp_mul _ _

end Barrier.ShortCut
