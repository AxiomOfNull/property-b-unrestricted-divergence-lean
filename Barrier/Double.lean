import Barrier.Crowd

noncomputable section
namespace Barrier.ShortCut
open Finset ErdosAsymptotic.Grid Real Plant
open scoped Classical
variable {V I C : Type} [DecidableEq V] [Fintype V] [Fintype C]

open Rows
variable {D L t s : ℕ} [NeZero D] (M : System V (Fin D) I) {a n : ℝ}

def gate (F : Finset V) (s : ℕ) (v : V) (u : Fin D) := v ∈ F → s < M.time v u

def double (F Z : Finset V) (s t : ℕ) (x : V → Fin D) :=
  above M F s x ∧ ∃ v ∈ Z, ∃ u ∈ Z.erase v, arrived M t x v ∧ arrived M t x u

theorem double_bound (F Z : Finset V) (r : V → ℕ) (b : ℝ) (hb : 0 ≤ b)
    (hp : ∀ v ∈ Z, probAt (gate M F s) v (fun x => M.time v x ≤ t) ≤ b*(r v:ℝ)) :
    pr (double M F Z s t) ≤ pr (above M F s) * (b * velocity r Z)^2 := by
  let Q v x := M.time v x ≤ t
  let R := gate M F s
  let P v u x := box R x ∧ ∀ w ∈ ({v,u} : Finset V), Q w (x w)
  have hc (v) (hv : v ∈ Z) (u) (hu : u ∈ Z.erase v) :
      pr (P v u) ≤ pr (above M F s) * ((b*r v)*(b*r u)) := by
    have he := (mem_erase.mp hu).1.symm
    unfold P
    rw [box_inter R Q,prod_pair he]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hp v hv) (hp u (mem_erase.mp hu).2)
      (div_nonneg (pr_nn _) (pr_nn _)) (by positivity)) (pr_nn (box R))
  refine le_trans (union_bound (I:=Z) (Q:=fun v x => ∃ u ∈ Z.erase v, P v u x) ?_) ?_
  · rintro x ⟨hh,v,hv,u,hu,h₁,h₂⟩
    refine ⟨v,hv,u,hu,hh,?_⟩
    intro w hw
    rcases mem_insert.mp hw with he|he
    · subst w;exact h₁
    rw [mem_singleton.mp he];exact h₂
  rw [sq,velocity,mul_sum,mul_sum, mul_sum]
  refine sum_le_sum fun v hv => ?_
  refine le_trans (union_bound (I:=Z.erase v) (Q:=P v) (fun _ h => h)) ?_
  refine (sum_le_sum (hc v hv)).trans ?_
  rw [mul_comm _ (b*(r v:ℝ)),mul_sum,mul_sum]
  exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
    (fun _ _ _ => mul_nonneg (pr_nn _) (by positivity))

end Barrier.ShortCut
