import Barrier.LeftCover

noncomputable section
namespace Barrier.ShortCut
open Finset ErdosAsymptotic.Grid Real Plant
open scoped Classical
variable {V I C : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Rows Factory Restrict
variable (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R l : ℕ} [NeZero (size n k)] {a A η X B g : ℝ}



variable {s t : ℕ} {F : Finset V} {d : ℝ}




open Arena


def tiePrice (n k R : ℕ) :=
  (Fintype.card V:ℝ) * (∑ v, (speed S.fresh R v:ℝ)) / (size n k:ℝ)

def cost (n k U Z R J : ℕ) (A g : ℝ) :=
  oddCost n U R A g + (bulk A n (trend n k U (2*J*(100*k))*n) +
    (tiePrice S n k R + broadCost A n U Z R))

theorem four {Y : Type} [Fintype Y] (P Q T U : Y → Prop) :
    pr (fun y => P y ∨ Q y ∨ T y ∨ U y) ≤ pr P + (pr Q + (pr T + pr U)) :=
  (union_two P (fun y => Q y ∨ T y ∨ U y) (fun _ h => h)).trans
    (add_le_add le_rfl ((union_two Q (fun y => T y ∨ U y) (fun _ h => h)).trans
    (add_le_add le_rfl (union_two T U (fun _ h => h)))))

variable {Z J : ℕ} (hz : Fits n k U Z R) (hs : Pruned q S A n η X B g)
    (hA : 0 < A) (hr : q.R = (R:ℝ)) (hg : 0 ≤ g)
    (hsmall : 2*((U:ℝ)+Z)*g ≤ 1) (hb : 3*strip n U Z R ≤ 1)
include hz hs hA hr hg hsmall hb

theorem other_price (hJ : 2*J*(100*k) ≤ span k U Z) :
    pr (other S q c n k U Z R J g) ≤ cost S n k U Z R J A g := by
  let rows := usual S q n g
  let M := run n k U R S (rows c) (span k U Z) 0
  let E i := filled M (S.edge i) (2*J*(100*k))
  have live (b) (i) (hi : i ∈ rows b) : S.live b i := (mem_filter.mp hi).2.1
  have reg (b) (i) (hi : i ∈ rows b) :
      |velocity (speed S.fresh R) (S.edge i)-n| ≤ g*n := by
    rw [velocity_eq S hs.reduced.sound hr i]
    exact (mem_filter.mp hi).2.2.le
  refine (four (erratic S q c n k U Z R g) (fun x => ∃ i ∈ rows c, E i x)
    (fun x => Collision (fun v => M.time v (x v)) 0 (span k U Z)) (broad S rows c n k U Z R)).trans ?_
  exact add_le_add (erratic_cost S q c hz hs hA hr)
    (add_le_add ((union_bound (I:=rows c) (Q:=E) (fun _ h => h)).trans
      (upper_sum S q rows c hz hA hs live hg hsmall reg hJ))
      (add_le_add (collision_cost M (window S (rows c) (span k U Z) 0 hz) le_rfl)
        (broad_price S q rows c hz hA hs live hg hsmall reg hb)))

end Barrier.ShortCut
