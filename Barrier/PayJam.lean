import Barrier.JamBound

noncomputable section
namespace Barrier.Deep
open Rows Factory Finset ErdosAsymptotic.Grid Real Restrict ShortCut
open scoped Classical

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
    (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R t u w : ℕ} [NeZero (size n k)] {a A η X B g : ℝ}





def pending (G : Arena V I) (m j : ℕ) :=
  ∃ c, ∃ i ∈ G.rows (!c), ∃ s, 0 < s ∧ s ≤ G.cut c ∧ G.startAt c s i ∧
    ((s+4*m*G.step ≤ G.cut c ∧ G.TerminalTest c i s (G.finalLevel c s)) ∨
      ∃ l, j < l ∧ l ≤ G.J ∧ G.Prescribed c i s l)

theorem pay_jam (h : Fits n k U T R) (hA : 0 < A) (hs : Pruned q S A n η X B g)
    (hg : 0 < g) (hg' : g ≤ 1/2) (hsmall : 2*((U:ℝ)+T)*g ≤ 1)
    (hr : q.R = (R:ℝ)) (hi : Bool → ℕ) (hsum : hi true + hi false = 2*cut k U)
    (m J j : ℕ) (hm : ∀ c, m*(100*k) ≤ hi c) (hu : ∀ c, hi c ≤ span k U T) :
    pr (fun x => leftOver (game S (usual S q n g) h hi hsum J x) m j) ≤
    pr (fun x => pending (game S (usual S q n g) h hi hsum J x) m j) + 2*jamCost A n k U T m := by
  let G := game S (usual S q n g) h hi hsum J
  let P c x := (G x).Jam c (hi c-m*(100*k))
  refine (Arena.union_two (fun x => pending (G x) m j) (fun x => ∃ c ∈ univ, P c x)
    ?_).trans (add_le_add le_rfl ?_)
  · rintro x ⟨c,hc|hc⟩
    · exact Or.inr ⟨c,mem_univ _,hc⟩
    exact Or.inl ⟨c,hc⟩
  let rows := usual S q n g
  have live (b) (i) (hi : i ∈ rows b) : S.live b i := (mem_filter.mp hi).2.1
  have reg (b) (i) (hi : i ∈ rows b) :
      |velocity (speed S.fresh R) (S.edge i)-n| ≤ g*n := by
    rw [velocity_eq S hs.reduced.sound hr i]
    exact (mem_filter.mp hi).2.2.le
  have h₁ (c) := jam_bound S q rows c h hA hs live hg.le hsmall reg hr
    (by linarith only [hg']) hi hsum m J (hm c) (hu c)
  refine (union_bound (I:=univ) (Q:=P) (fun _ hx => hx)).trans ?_
  rw [Fintype.sum_bool,two_mul]
  exact add_le_add (h₁ true) (h₁ false)

end Barrier.Deep
