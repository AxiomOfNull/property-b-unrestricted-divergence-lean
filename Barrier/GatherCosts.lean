import Barrier.JointControl

noncomputable section
namespace Barrier.Close
open Rows Factory Finset ErdosAsymptotic.Grid Real Restrict ShortCut Arena
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
    {S : Board V I} {q : Rates} {rows : Bool → Finset I} {c : Bool}
    {n k U T R t u w j s J l : ℕ} [NeZero (size n k)] {A η X B g : ℝ}

abbrev sys (S : Board V I) (rows : Bool → Finset I) (c : Bool) (n k U T R : ℕ) :=
  run n k U R S (rows c) (span k U T) 0

variable {P : I → (V → Fin (size n k)) → Prop}
variable (h : Control S q rows n k U T R A η X B g)
    {i e : I} {v : V} 
include h

theorem Control.collect (c : Bool) {K : ℝ} (hk : 0 ≤ K)
    (hp : ∀ i ∈ rows (!c), pr (P i) ≤
      ∑ y ∈ pairs (sys S rows c n k U T R) (S.edge i),
        K * (weights S q c i y.2 * (speed S.fresh R y.1:ℝ))) :
    pr (fun x => ∃ i ∈ rows (!c), P i x) ≤ K * 161 := by
  have h₁ := pay_speed S q c h.pruned
  unfold duo Sign.bill at h₁
  refine (union_bound (I:=rows (!c)) (Q:=P) (fun _ hh => hh)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ hk)
  simp_rw [mul_sum]
  have nn i e : 0 ≤ K * (weights S q c i e * speedBill S q i e) :=
    mul_nonneg hk (mul_nonneg (wnn S q c i e) (speed_nn S q i e))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (rows (!c)))
    (fun i _ _ => sum_nonneg fun e _ => nn i e))
  refine sum_le_sum fun i hi => (hp i hi).trans ?_
  refine unique_sum S (S.edge i) _ _ (nn i) ?_
  intro y hy
  have he : S.edge y.2 ∩ S.edge i = {y.1} := (mem_filter.mp hy).2
  exact ⟨he,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (speed_contact S q h.speedEq he) (wnn S q _ _ _)) hk⟩

end Barrier.Close
