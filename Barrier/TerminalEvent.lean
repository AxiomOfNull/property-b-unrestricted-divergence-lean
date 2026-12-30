import Barrier.EndRoute
import Barrier.EndTail

noncomputable section
namespace Barrier.Close
open Rows Factory Finset ErdosAsymptotic.Grid Real Restrict ShortCut Arena
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
    {S : Board V I} {q : Rates} {rows : Bool → Finset I} {c : Bool}
    {n k U T R t u w j s J l : ℕ} [NeZero (size n k)] {A η X B g : ℝ}

open Deep

variable {T₀ : ℕ} (h₀ : Fits n k U T₀ R) (hi : Bool → ℕ)
  (hsum : hi true + hi false = 2*cut k U)

variable (h : Control S q rows n k U T R A η X B g)
    {i e : I} {v : V} 
include h

theorem Control.left (c : Bool) (he : 2*J*(100*k) ≤ span k U T) :
    pr (leftEnd S rows c n k U T R J) ≤ bulk A n (trend n k U (2*J*(100*k))*n) := by
  let P e := filled (sys S rows c n k U T R) (S.edge e) (2*J*(100*k))
  rw [show leftEnd S rows c n k U T R J = (fun x => (fun y => ∃ e ∈ rows c, P e y)
    (reflect c x)) from rfl,invariant c (fun y => ∃ e ∈ rows c, P e y)]
  exact (union_bound (I:=rows c) (Q:=P) (fun _ hx => hx)).trans
    (upper_sum S q rows c h.fit h.pos h.pruned h.live h.nn h.small h.width he)

theorem Control.terminal_event {m : ℕ} (hm : 100 ≤ m) (hm' : m ≤ J)
    (he : 2*J*(100*k) ≤ span k U T) (ht : ∀ c, hi c ≤ 24*J*(100*k))
    (hu : ∀ c, hi c ≤ span k U T) :
    pr (fun x => ending (game S rows h₀ hi hsum J x) m) ≤
      2*bulk A n (trend n k U (2*J*(100*k))*n) + ∑ j ∈ Icc m J, endCost A j := by
  let P j c := endBlock S rows c n k U T R (hi c) j
  refine (union_two _ _ (route h₀ hi hsum S rows T hm' ht)).trans (add_le_add ?_ ?_)
  · refine (union_bound (I:=univ) (Q:=fun c => leftEnd S rows c n k U T R J)
      (fun _ hx => hx)).trans ?_
    rw [Fintype.sum_bool,two_mul];exact add_le_add (h.left true he) (h.left false he)
  refine (union_bound (I:=Icc m J) (Q:=fun j x => ∃ c ∈ univ, ∃ f ∈ univ, P j c f x)
    (fun _ hx => hx)).trans (sum_le_sum fun j hj => ?_)
  have hj' : 1 ≤ j := le_trans (by omega : 1 ≤ m) (mem_Icc.mp hj).1
  have pay (c) : pr (fun x => ∃ f ∈ univ, P j c f x) ≤ 2*((reach j:ℝ)*endFee A j*161) := by
    refine (union_bound (I:=univ) (Q:=P j c) (fun _ hx => hx)).trans ?_
    rw [Fintype.sum_bool,two_mul]
    exact add_le_add (h.end_one true c hj' (hu c)) (h.end_one false c hj' (hu c))
  refine (union_bound (I:=univ) (Q:=fun c x => ∃ f ∈ univ, P j c f x)
    (fun _ hx => hx)).trans ?_
  rw [Fintype.sum_bool,endCost,two_mul];exact add_le_add (pay true) (pay false)

theorem Control.both {m : ℕ} (hm : 100 ≤ m) (hm' : m ≤ J) (hl : 100 ≤ l)
    (he : 2*J*(100*k) ≤ span k U T) (ht : ∀ c, hi c ≤ 24*J*(100*k))
    (hw : ∀ c, hi c+(J+1)*(100*k) ≤ span k U T) :
    pr (fun x => pending (game S rows h₀ hi hsum J x) m l) ≤
      (2*bulk A n (trend n k U (2*J*(100*k))*n) + ∑ j ∈ Icc m J, endCost A j)
        + ∑ j ∈ Icc (l+1) J, tripleCost A j := by
  let G := game S rows h₀ hi hsum J
  refine (union_two (fun x => ending (G x) m) (fun x => growing (G x) l) ?_).trans
    (add_le_add (h.terminal_event h₀ hi hsum hm hm' he ht (fun c =>
      (Nat.le_add_right _ _).trans (hw c))) (h.growing_sum h₀ hi hsum hl hw))
  rintro x ⟨c,i,hi,s,hp,hs,hm,hx | hx⟩
  · exact Or.inl ⟨c,i,hi,s,hp,hs,hm,hx⟩
  exact Or.inr ⟨c,i,hi,s,hp,hs,hm,hx⟩

end Barrier.Close
