import Barrier.OverlapCost
import Barrier.EnvelopeCosts
import Barrier.ClockFit

noncomputable section
namespace Barrier.Close
open Rows Factory Finset ErdosAsymptotic.Grid Real Restrict ShortCut Arena
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
    {S : Board V I} {q : Rates} {rows : Bool → Finset I} {c : Bool}
    {n k U T R t u w j s J l : ℕ} [NeZero (size n k)] {A η X B g : ℝ}

variable {H : ℝ} {b m : ℕ} (p : Ready A H b l m n J R)
include p

theorem Ready.account (h₀ : Fits n k (20*J) (baseLen b l m) R)
    (S : Board V I) (q : Rates)
    (hf : 2*(∑ v, speed S.fresh R v) ≤ k)
    (ht : Fintype.card V*(∑ v, speed S.fresh R v) ≤ k)
    (hr : q.R = (R:ℝ)) (hs : Pruned q S A n η X B (slack J))
    (hm : 100 ≤ m) (hl : 100 ≤ l)
    (ht₁ : ∑ j ∈ Icc (l+1) J, tripleCost A j ≤ allot)
    (ht₂ : ∑ j ∈ Icc m J, endCost A j ≤ allot)
    (ht₃ : Deep.jamCost A n k (20*J) (baseLen b l m) m ≤
      Deep.zeroCost A n k (20*J) (baseLen b l m) + allot)
    (i : ℕ) (hi : i < 100*k*b)
    (hsum : line k (20*J) i true + line k (20*J) i false = 2*cut k (20*J)) :
    pr (fun x => Deep.pending (game S (usual S q n (slack J)) h₀ (line k (20*J) i) hsum J x) m l) +
      2*Deep.jamCost A n k (20*J) (baseLen b l m) m +
      2*ShortCut.cost S n k (20*J) (extend (baseLen b l m) J) R J A (slack J) ≤ 1/8 := by
  obtain ⟨_,hh,hw,he⟩ := p.horizon h₀.fine hi
  have hd := p.control h₀.fine S q hf hr hs
  have hJ := p.room.2.1
  have hx := hd.both h₀ (line k (20*J) i) hsum hm (by omega : m ≤ J) hl he hh hw
  have h₁ := p.zeroBound k
  have h₂ := p.earlyBound h₀
  have h₃ := p.oddBound
  have h₄ := p.broadBound
  have h₅ := p.tieBound S h₀.fine ht
  unfold ShortCut.cost
  have ha : 16*allot ≤ 1/8 := by unfold allot;norm_num
  linarith only [hx,h₁,h₂,h₃,h₄,h₅,ht₁,ht₂,ht₃,ha]

end Barrier.Close
