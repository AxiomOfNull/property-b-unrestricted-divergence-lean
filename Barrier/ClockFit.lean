import Barrier.JointClock
import Barrier.TerminalEvent

noncomputable section
namespace Barrier.Close
open Rows Factory Finset ErdosAsymptotic.Grid Real Restrict ShortCut Arena
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
    {S : Board V I} {q : Rates} {rows : Bool → Finset I} {c : Bool}
    {n k U T R t u w j s J l : ℕ} [NeZero (size n k)] {A η X B g : ℝ}

variable {H : ℝ} {b m : ℕ} (p : Ready A H b l m n J R)
include p

namespace Ready
theorem room : b+4*m < 20*J ∧ 4*m ≤ J ∧ 1 ≤ J := by
  have hl := p.long;unfold baseLen at hl;omega

theorem horizon {i : ℕ} (hk : 0 < k) (hi : i < 100*k*b) :
    let Z := extend (baseLen b l m) J
    (∀ c, line k (20*J) i c+J*(100*k)+2*J*(100*k) ≤ span k (20*J) Z) ∧
    (∀ c, line k (20*J) i c ≤ 24*J*(100*k)) ∧
    (∀ c, line k (20*J) i c+(J+1)*(100*k) ≤ span k (20*J) Z) ∧
    2*J*(100*k) ≤ span k (20*J) Z := by
  intro Z
  have hl (c) : line k (20*J) i c ≤ span k (20*J) (baseLen b l m) :=
    (Nat.le_add_right _ _).trans (line_inside hk p.room.1 (j:=l)
      (show b+(l+1) ≤ baseLen b l m from Nat.le_add_right _ _) hi c).2
  have ha : span k (20*J) (baseLen b l m) ≤ 24*J*(100*k) := by
    rw [Nat.mul_comm (24*J)]
    exact Nat.mul_le_mul_left _ (by have := p.enough;omega)
  have hz : span k (20*J) Z = span k (20*J) (baseLen b l m)+3*(J*(100*k)) := by
    unfold Z extend span;ring
  have h₀ : 100*k ≤ J*(100*k) := Nat.le_mul_of_pos_left _ p.room.2.2
  refine ⟨fun c => ?_,fun c => (hl c).trans ha,fun c => ?_,?_⟩
  · rw [Nat.mul_assoc];have := hl c;omega
  · rw [Nat.add_mul];have := hl c;omega
  rw [Nat.mul_assoc];omega

theorem control (hk : 0 < k) (S : Board V I) (q : Rates)
    (hf : 2*(∑ v, speed S.fresh R v) ≤ k) (hr : q.R = (R:ℝ))
    (hs : Pruned q S A n η X B (slack J)) :
    Control S q (usual S q n (slack J)) n k (20*J) (extend (baseLen b l m) J)
      R A η X B (slack J) := by
  refine ⟨p.fits hk le_rfl,p.pos,hs,fun _ _ hi => (mem_filter.mp hi).2.1,
    hr,hf,p.narrow_end,(slack_bounds _).1.le,(slack_bounds _).2,p.small,?_⟩
  intro c i hi
  rw [velocity_eq S hs.reduced.sound hr i]
  exact (mem_filter.mp hi).2.2.le

end Ready

end Barrier.Close
