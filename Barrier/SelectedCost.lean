import Barrier.PeelLabel

noncomputable section
namespace Barrier.Rows
open Finset ErdosAsymptotic.Grid
open scoped Classical
variable {V R ι : Type} [Fintype V] [DecidableEq V] {D : ℕ} [NeZero D]
    (M : System V (Fin D) R) (F : Finset V)

open Triples Plant
variable {r b : V → ℕ} {n Q H e : ℝ} {L : ℕ} {hn : 0 < velocity r F}

open ErdosAsymptotic.Colour
variable {s t u j : ℕ}

def Triple (d g s t u j : ℕ) (l : Fin 3 → ℕ) :=
  selected M F s t u j (Long M F d u g l)
def Fourth (r : V → ℕ) (β : ℝ) (d g s t u j : ℕ) :=
  selected M F s t u j (fun (a : Option (Fin 3) → V) x =>
    Opportunity M F r u g x ≤ β ∧ Long M F d u g (fun _ => u) a x)

theorem triple_cost (ht : Band M b r L) (hs : s < u) (hu : u ≤ L)
    (hn : 0 < velocity r F) (n Q H e : ℝ) {d g c : ℕ} (hd : d ≤ u)
    (l : Fin 3 → ℕ) (hl : ∀ i, l i ≤ u) (hc : l 0 ≤ c) :
    pr (Triple M F d g s t u j l) ≤ insidePrice M F r s t u j 3 * overhead *
      (contactPlan M F r hn n Q H e).score d c (u+g) (pairs M F) := by
  have ha := select_upper M F (t:=t) (j:=j) ht hs hu hn
    (Long M F d u g l) (long_reads M F l)
  rw [Fintype.card_fin] at ha
  rw [mul_assoc]
  refine ha.trans (mul_le_mul_of_nonneg_left ?_ (inside_nonneg _ _ _ _ _ _ _ _))
  rw [Plan.score,← Law.mul]
  apply Law.mono
  intro a
  refine (keep_all M F d u g l a ht.rule ht.speed hd hl (by simp)).trans
    (mul_le_mul_of_nonneg_left (pr_mono ?_) overhead_pos.le)
  exact play_plain M F r hn n Q H e hc

theorem fourth_cost (ht : Band M b r L) (hs : s < u) (hu : u ≤ L)
    (hn : 0 < velocity r F) (n Q H e : ℝ) {d g : ℕ} (hd : d ≤ u)
    {β : ℝ} (hb : 0 ≤ β) :
    pr (Fourth M F r β d g s t u j) ≤
      insidePrice M F r s t u j 4 * (overhead * (β/velocity r F)) *
      (contactPlan M F r hn n Q H e).score d u (u+g) (pairs M F) := by
  have ha := select_upper M F (t:=t) (j:=j) ht hs hu hn
    (fun (a : Option (Fin 3) → V) x =>
      Opportunity M F r u g x ≤ β ∧ Long M F d u g (fun _ => u) a x)
    (fun a => (opp_reads M F r β).and (long_reads M F _ a))
  rw [Fintype.card_option,Fintype.card_fin,peel_avg] at ha
  rw [mul_assoc]
  refine ha.trans (mul_le_mul_of_nonneg_left ?_ (inside_nonneg _ _ _ _ _ _ _ _))
  rw [Plan.score,← Law.mul]
  apply Law.mono
  intro a
  refine (price_fourth M F hb hn ht d g hd a).trans
    (mul_le_mul_of_nonneg_left (pr_mono ?_) (mul_nonneg overhead_pos.le (div_nonneg hb hn.le)))
  exact play_plain M F r hn n Q H e (l:=fun _ => u) le_rfl

end Barrier.Rows
