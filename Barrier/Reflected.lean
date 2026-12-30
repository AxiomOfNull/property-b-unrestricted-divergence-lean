import Barrier.Factory

noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]

variable {n k U T R : ℕ} [NeZero (size n k)]
def reflect {D : ℕ} (c : Bool) (x : V → Fin D) (v : V) :=
  if c then x v else (x v).rev

theorem invariant {D : ℕ} (c : Bool) (P : (V → Fin D) → Prop) :
    pr (fun x => P (reflect c x)) = pr P := by
  let e : (V → Fin D) ≃ (V → Fin D) := {
    toFun := reflect c
    invFun := reflect c
    left_inv := fun x => by cases c <;> funext v <;> simp [reflect]
    right_inv := fun x => by cases c <;> funext v <;> simp [reflect] }
  unfold pr E
  rw [← Equiv.sum_comp e (fun x => bit (P x))];rfl

theorem opposite (h : Fits n k U T R) (a : ℕ) (ha : a ≤ R) (hp : 0 < a)
    (cutoff : Bool → ℕ) (sum : cutoff true + cutoff false = 2*cut k U)
    (x : Fin (size n k)) :
    tick (base n k U a) a x.rev ≤ cutoff false ↔
      ¬ tick (base n k U a) a x ≤ cutoff true := by
  have he : (base n k U a+a*cutoff true)+(base n k U a+a*cutoff false) = size n k := by
    calc
      _ = 2*base n k U a + a*(cutoff true+cutoff false) := by ring
      _ = 2*(base n k U a+100*k*U*a) := by rw [sum];unfold cut;ring
      _ = size n k := by rw [(h.lower ha).2];unfold size;ring
  rw [through hp,through hp]
  simp only [Fin.val_rev]
  omega

variable (S : Restrict.Board V I) (rows : Bool → Finset I)
    (h : Fits n k U T R) (cutoff : Bool → ℕ)

def game (h : Fits n k U T R) (cutoff : Bool → ℕ)
    (sum : cutoff true + cutoff false = 2*cut k U)
    (J : ℕ) (x : V → Fin (size n k)) : Arena V I where
  edge := S.edge
  rows := rows
  start v := decide (tick (base n k U (speed S.fresh R v)) (speed S.fresh R v) (x v) ≤ cutoff true)
  time c := stamp (run n k U R S (rows c) (span k U T) 0) (reflect c x)
  cut := cutoff
  exactCut := by
    intro c v
    have he := opposite h _ (speed_le S.fresh h.nonzero v) (speed_pos _ h.nonzero _) cutoff sum (x v)
    cases c <;> simp only [stamp,run,reflect,Bool.false_eq_true,ite_false,ite_true,
      decide_eq_true_eq,decide_eq_false_iff_not]
    exact he
  J := J
  step := 100*k
  step_pos := Nat.mul_pos (by decide) h.fine

end Barrier.Factory
