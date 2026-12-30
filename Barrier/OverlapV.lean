import Barrier.Remainder
import Barrier.Ties

noncomputable section
namespace Barrier.ShortCut
open Finset ErdosAsymptotic.Grid Real Plant
open scoped Classical
variable {V I C : Type} [DecidableEq V] [Fintype V] [Fintype C]

open Rows
variable {D L t s : ℕ} [NeZero D] (M : System V (Fin D) I) {a n : ℝ}


variable (F G : Finset V) {b r : V → ℕ} {z : ℝ}

theorem one_overlap (h : Window M b r 0 L) (ht : t ≤ L)
    (hs : ∀ v ∈ F, probAt (gate M F 0) v (fun u => M.time v u ≤ t) ≤ z)
    (v : V) : probAt (gate M F 0) v (fun u => M.time v u ≤ t) ≤
      (if v ∈ F then 3*z else 1) * pr (fun u => M.time v u ≤ t) := by
  by_cases hv : v ∈ F
  · rw [ite_eq_left hv]
    have hz := (show 0 ≤ probAt (gate M F 0) v (fun u => M.time v u ≤ t)
      from div_nonneg (pr_nn _) (pr_nn _)).trans (hs v hv)
    exact (hs v hv).trans (by nlinarith only [mul_le_mul_of_nonneg_left (h.margin (Nat.zero_le _) ht v).1 hz])
  have he : gate M F 0 v = fun _ => True := by ext;simp [gate,hv]
  rw [probAt,he]
  simp [hv,show pr (fun _ : Fin D => True) = 1 by simp [pr,bit]]

theorem overlap_pair (h : Window M b r 0 L) (ht : t ≤ L)
    (hs : ∀ v ∈ F, probAt (gate M F 0) v (fun u => M.time v u ≤ t) ≤ z)
    (hz : 0 ≤ z) (hz' : 3*z ≤ 1) (hc : 1 < (G ∩ F).card) :
    pr (fun x => above M F 0 x ∧ filled M G t x) ≤
      (3*z)^2 * (pr (above M F 0) * pr (filled M G t)) := by
  let P (v : V) (u : Fin D) := M.time v u ≤ t
  let R := gate M F 0
  have he : filled M G t = (fun x => ∀ v ∈ G, P v (x v)) := rfl
  have he' : above M F 0 = box R := rfl
  rw [he,he',box_inter R P G,all_pr G P]
  refine le_trans (mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (s:=G) (fun v _ => div_nonneg (pr_nn _) (pr_nn _))
      (fun v _ => one_overlap M F h ht hs v)) (pr_nn (box R))) ?_
  rw [prod_mul_distrib,← prod_filter,show G.filter (fun v => v ∈ F) = G ∩ F by ext;simp,
    prod_const,mul_left_comm (pr _)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) hz' hc)
    (mul_nonneg (pr_nn _) (prod_nonneg fun _ _ => pr_nn _))

end Barrier.ShortCut
