import Barrier.FewTails

noncomputable section
namespace Barrier.ShortCut
open Finset ErdosAsymptotic.Grid Real Plant
open scoped Classical
variable {V I C : Type} [DecidableEq V] [Fintype V] [Fintype C]

open Rows
variable {D L t s : ℕ} [NeZero D] (M : System V (Fin D) I) {a n : ℝ}


def tie (v w : V) (t : ℕ) (x : V → Fin D) :=
  0 < M.time w (x w) ∧ M.time w (x w) ≤ t ∧ M.time v (x v) = M.time w (x w)

theorem tie_cost {b r : V → ℕ} (h : Window M b r 0 L)
    {v w : V} (hne : v ≠ w) (ht : t ≤ L) :
    pr (tie M v w t) ≤ (r v:ℝ)/D := by
  let Q (z : Fin D) (x : V → Fin D) :=
    0 < M.time w z ∧ M.time w z ≤ t ∧ M.time v (x v) = M.time w z
  refine le_trans (charge_key (fun u => u = w) (fun x => x w) (tie M v w t) Q
    (fun _ => (r v:ℝ)/D) (fun _ _ hx => hx w rfl) ?_ (fun _ hx => hx) ?_) (E_const _).le
  · intro z x y he
    unfold Q;rw [he v hne]
  intro x
  by_cases hh : 0 < M.time w (x w) ∧ M.time w (x w) ≤ t
  · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hh.1.ne'
    refine le_trans (pr_mono (B:=fun y => M.time v (y v) = j+1)
      (fun y hy => hy.2.2.trans hj)) ?_
    rw [one_pr v (fun u => M.time v u = j+1)]
    exact h.atom (by omega) v
  have he : pr (Q (x w)) = 0 := by
    have he' (y) : ¬Q (x w) y := fun hy => hh ⟨hy.1,hy.2.1⟩
    simp [pr,bit,he']
  exact he.le.trans (by positivity)

theorem collision_cost {b r : V → ℕ} (h : Window M b r 0 L) (ht : t ≤ L) :
    pr (fun x : V → Fin D => Arena.Collision (fun v => M.time v (x v)) 0 t) ≤
      Fintype.card V * (∑ v, (r v:ℝ)) / (D:ℝ) := by
  let P v x := ∃ w ∈ univ.erase v, tie M v w t x
  refine (union_bound (I:=univ) (Q:=P) ?_).trans ?_
  · rintro x ⟨v,w,h₁,h₂,h₃,h₄⟩
    exact ⟨v,mem_univ _,w,mem_erase.mpr ⟨h₃.symm,mem_univ _⟩,h₁,h₂,h₄⟩
  rw [mul_sum,div_eq_mul_inv,sum_mul]
  refine sum_le_sum fun v _ => ?_
  rw [← div_eq_mul_inv]
  refine (union_bound (I:=univ.erase v) (Q:=fun w => tie M v w t) (fun _ hx => hx)).trans ?_
  refine (sum_le_sum (fun w hw => tie_cost M h (mem_erase.mp hw).1.symm ht)).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,mul_div_assoc]

end Barrier.ShortCut
