import Barrier.EndSum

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


def broad (n k U T R : ℕ) (x : V → Fin (size n k)) :=
  let M := run n k U R S (rows c) (span k U T) 0
  ∃ i ∈ rows (!c), ∃ j ∈ rows c,
    1 < (S.edge j ∩ S.edge i).card ∧ above M (S.edge i) 0 x ∧
      filled M (S.edge j) (span k U T) x

def strip (n U T R : ℕ) := lengthCost (U+T)/n*R
def broadCost (A : ℝ) (n U T R : ℕ) :=
  (3*strip n U T R)^2 * (bulk A n (2*U) * bulk A n (2*T))


theorem broad_price (hz : 3*strip n U T R ≤ 1) :
    pr (broad S rows c n k U T R) ≤ broadCost A n U T R := by
  let L := span k U T
  let M := run n k U R S (rows c) L 0
  let P i j x := 1 < (S.edge j ∩ S.edge i).card ∧ above M (S.edge i) 0 x ∧ filled M (S.edge j) L x
  have hv (i) (v) (hv : v ∈ S.edge i) :
      probAt (gate M (S.edge i) 0) v (fun x => M.time v x ≤ L) ≤ strip n U T R := by
    have hh : L ≤ 0+(U+T+1)*(100*k) := by
      unfold L span
      rw [Nat.mul_comm (100*k),zero_add];exact Nat.mul_le_mul_right _ (by omega)
    exact (strip_gate S rows c h (Nat.zero_le _) hh v hv).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (speed_le S.fresh h.nonzero v))
        (by unfold lengthCost;positivity))
  have h₁ := lower_sum S q rows c h hA hs hc hg hsmall hf
  have h₂ := upper_sum S q rows c h hA hs hc hg hsmall hf le_rfl
  rw [trend_end h] at h₂
  refine le_trans (union_bound (I:=rows (!c)) (Q:=fun i x => ∃ j ∈ rows c, P i j x)
    (fun _ hx => hx)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂
    (sum_nonneg fun _ _ => pr_nn _) (by unfold bulk;positivity)) (sq_nonneg (3*strip n U T R)))
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun i _ => ?_
  refine (union_bound (I:=rows c) (Q:=P i) (fun _ hx => hx)).trans ?_
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hcard : 1 < (S.edge j ∩ S.edge i).card
  · exact (pr_mono (B:=fun x => above M (S.edge i) 0 x ∧ filled M (S.edge j) L x)
      (fun _ hx => hx.2)).trans (overlap_pair M _ _ (window S (rows c) L 0 h) le_rfl
        (hv i) (by unfold strip lengthCost;positivity) hz hcard)
  have h₀ : pr (P i j) = 0 := by simp [P,pr,bit,hcard]
  change pr (P i j) ≤ _
  rw [h₀]
  exact mul_nonneg (sq_nonneg _) (mul_nonneg (pr_nn _) (pr_nn _))

end Barrier.ShortCut
