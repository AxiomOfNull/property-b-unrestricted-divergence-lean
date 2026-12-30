import Barrier.GrowingIntegral

noncomputable section
namespace Barrier.Close
open Rows Factory Finset ErdosAsymptotic.Grid Real Restrict ShortCut Arena
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
    {S : Board V I} {q : Rates} {rows : Bool → Finset I} {c : Bool}
    {n k U T R t u w j s J l : ℕ} [NeZero (size n k)] {A η X B g : ℝ}

def growing (G : Arena V I) (l : ℕ) :=
  ∃ c, ∃ i ∈ G.rows (!c), ∃ s, 0 < s ∧ s ≤ G.cut c ∧ G.startAt c s i ∧
    ∃ j, l < j ∧ j ≤ G.J ∧ G.Prescribed c i s j

def tripleCost (A : ℝ) (j : ℕ) := 2*(2*(tripleFee A j*161))

variable {T₀ : ℕ} (h₀ : Fits n k U T₀ R) (hi : Bool → ℕ)
  (hsum : hi true + hi false = 2*cut k U)

variable (h : Control S q rows n k U T R A η X B g)
    {i e : I} {v : V} 
include h

theorem Control.growing_sum (hl : 100 ≤ l)
    (hw : ∀ c, hi c+(J+1)*(100*k) ≤ span k U T) :
    pr (fun x => growing (game S rows h₀ hi hsum J x) l) ≤
      ∑ j ∈ Icc (l+1) J, tripleCost A j := by
  let P j c f x := ∃ i ∈ rows (!c),
    occurs S rows c n k U T R (hi c) j f i (reflect c x)
  refine le_trans (union_bound (I:=Icc (l+1) J) (Q:=fun j x =>
    ∃ c ∈ univ, ∃ f ∈ univ, P j c f x) ?_) ?_
  · rintro x ⟨c,i,hi',s,hs,ht,hm,j,hj,hj',hp⟩
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    refine ⟨j,mem_Icc.mpr ⟨hj,hj'⟩,c,mem_univ _,?_⟩
    obtain ⟨f,hf,hx⟩ := capture (M:=sys S rows c n k U T R) (x:=reflect c x)
      (r:=speed S.fresh R) hp rfl rfl (by exact Subset.rfl) hm (by omega)
    refine ⟨f,mem_univ _,i,hi',s+(j+1)*(100*k),mem_image.mpr
      ⟨s,mem_filter.mpr ⟨mem_range.mpr ht,hf⟩,rfl⟩,?_⟩
    rw [slot,Nat.add_sub_cancel];exact hx
  refine sum_le_sum fun j hj => ?_
  obtain ⟨hj,hj'⟩ := mem_Icc.mp hj
  have pay (c f) : pr (P j c f) ≤ tripleFee A j*161 := by
    unfold P
    rw [invariant c (fun x => ∃ i ∈ rows (!c), occurs S rows c n k U T R (hi c) j f i x)]
    exact h.growing_integral c f (by omega) (le_trans (by gcongr) (hw c))
  have pay₂ (c) : pr (fun x => ∃ f ∈ univ, P j c f x) ≤ 2*(tripleFee A j*161) := by
    refine (union_bound (I:=univ) (Q:=P j c) (fun _ hx => hx)).trans ?_
    rw [Fintype.sum_bool,two_mul];exact add_le_add (pay c true) (pay c false)
  refine (union_bound (I:=univ) (Q:=fun c x => ∃ f ∈ univ, P j c f x) (fun _ hx => hx)).trans ?_
  rw [Fintype.sum_bool,tripleCost,two_mul]
  exact add_le_add (pay₂ true) (pay₂ false)

end Barrier.Close
