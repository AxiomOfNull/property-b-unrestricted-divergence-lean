import Barrier.SelectedCost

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

/-- A fixed minimum s+1 and group test. The stop w is u+g.
Some β requests the four-label low opportunity bound. -/
structure Frame where
  s : ℕ
  t : ℕ
  u : ℕ
  j : ℕ
  d : ℕ
  g : ℕ
  c : ℕ
  extra : Option ℝ

namespace Frame
variable (z : Frame)
def w := z.u+z.g
def l (i : Fin 3) := if i = 0 then z.c else z.u

def event (r : V → ℕ) :=
  match z.extra with
  | none => Triple M F z.d z.g z.s z.t z.u z.j z.l
  | some β => Fourth M F r β z.d z.g z.s z.t z.u z.j

def cost (r : V → ℕ) :=
  match z.extra with
  | none => insidePrice M F r z.s z.t z.u z.j 3 * overhead
  | some β => insidePrice M F r z.s z.t z.u z.j 4 * (overhead * (β/velocity r F))

def Valid (L : ℕ) :=
  z.s < z.u ∧ z.w ≤ L ∧ z.d ≤ z.c ∧ z.c ≤ z.u ∧
  ∀ β, z.extra = some β → 0 ≤ β ∧ z.c = z.u

theorem price (ht : Band M b r L) (hn : 0 < velocity r F)
    (n Q H e : ℝ) (h : z.Valid L) :
    0 ≤ z.cost M F r ∧
    pr (z.event M F r) ≤ z.cost M F r *
      (contactPlan M F r hn n Q H e).score z.d z.c z.w (pairs M F) := by
  obtain ⟨hs,hu,hd,hc,hβ⟩ := h
  have hi : z.u ≤ L := (Nat.le_add_right _ _).trans hu
  have hl (i) : z.l i ≤ z.u := by unfold Frame.l;split <;> [exact hc;exact le_rfl]
  unfold cost event
  cases he : z.extra with
  | none =>
    exact ⟨mul_nonneg (inside_nonneg _ _ _ _ _ _ _ _) overhead_pos.le,
      triple_cost M F ht hs hi hn n Q H e (hd.trans hc) z.l hl (by simp [Frame.l])⟩
  | some β =>
    have hv := hβ β he
    rw [hv.2]
    exact ⟨mul_nonneg (inside_nonneg _ _ _ _ _ _ _ _)
      (mul_nonneg overhead_pos.le (div_nonneg hv.1 hn.le)),
      fourth_cost M F ht hs hi hn n Q H e (hd.trans hc) hv.1⟩

end Frame

def exterior (s : ℕ) (Z : Finset V) :=
  ∏ v ∈ Z, pr (fun z => M.time v z ≤ s)

theorem exterior_bound (s : ℕ) (Z : Finset V) :
    pr (fun y => Z ⊆ mask M.time s y) ≤ exterior M s Z := by
  have he : (fun y => Z ⊆ mask M.time s y) =
      (fun y : V → Fin D => ∀ v ∈ Z, M.time v (y v) ≤ s) := by
    ext y;simp [Finset.subset_iff,mask]
  rw [he,all_pr Z (fun v z => M.time v z ≤ s)]
  exact le_rfl

end Barrier.Rows
