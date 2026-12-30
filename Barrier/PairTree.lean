import Barrier.SingleTree

noncomputable section
namespace Barrier.Restrict
open Real Finset ErdosAsymptotic.Grid
variable {V I : Type} [DecidableEq V] [Fintype I]

namespace Board
variable {q : Rates} (S : Position q V I)

theorem pair_next (hs : S.val.safe q) (ha : S.val.light q) {x y : V}
    (hx : x ∈ S.val.fresh) (hy : y ∈ S.val.fresh) (hne : x ≠ y)
    (hd : q.d ≤ S.val.pairMass q x y true + S.val.pairMass q x y false) : Next S := by
  have hy' := mem_erase.mpr ⟨hne.symm,hy⟩
  let P : Position q V I := ⟨S.val.keep₂ x y,(S.property.1.keep hx true).keep hy' true,S.property.2⟩
  have good (b : Bool) : (S.val.paint₂ x y b).legal q := by
    refine ⟨(S.property.1.paint hx b).paint hy' (!b),fun c => ?_⟩
    have hh := (S.val.dual q.z hne c).response.total_bounds (hs c)
    cases b <;> cases c
    · exact hh.1
    · exact hh.2
    · exact hh.2
    · exact hh.1
  let L : Position q V I := ⟨S.val.paint₂ x y true,good true⟩
  let R : Position q V I := ⟨S.val.paint₂ x y false,good false⟩
  have hcard := (card_erase_lt_of_mem hy').trans (card_erase_lt_of_mem hx)
  refine ⟨P,L,R,0,hcard,hcard,hcard,?_⟩
  refine pair_step (S:=node q S) (P:=node q P) (L:=node q L) (R:=node q R)
    (S.val.dual q.z hne true) (S.val.dual q.z hne false) (hs true) (hs false)
    q.dpos.le hd q.positive (by linarith [q.small]) (ha x hx true) (ha y hy true)
    (ha x hx false) (ha y hy false) q.pair S.val.mark ?_
  have hp : P.val.mark = fun i j => S.val.mark i j ∨
      S.val.hit x i ∧ S.val.hit x j ∨ S.val.hit y i ∧ S.val.hit y j :=
    mark_keep₂ _ _ _
  have hl : L.val.mark = S.val.mark := mark_paint₂ S.val hx hy hne true
  have hr : R.val.mark = S.val.mark := mark_paint₂ S.val hx hy hne false
  rw [← hp,residue,residue,← hl, residue,hl,← hr,residue]
  have h₁ : avg q.θ (P.val.bill q true) (L.val.bill q true) (R.val.bill q true) ≤
      S.val.bill q true + q.d/8 :=
    pair_drift S.property.1 hne true (ha x hx true) (ha y hy true)
  have h₂ : avg q.θ (P.val.bill q false) (R.val.bill q false) (L.val.bill q false) ≤
      S.val.bill q false + q.d/8 :=
    pair_drift S.property.1 hne false (ha x hx false) (ha y hy false)
  unfold avg at *
  linarith only [h₁,h₂]

def done := S.val.safe q → S.val.light q ∧ S.val.sparse q

theorem progress (hn : ¬ done S) : Next S := by
  classical
  by_contra ht
  refine hn fun hs => ?_
  have h : S.val.light q := by
    intro x hx c
    have hh : max (S.val.degree q x true) (S.val.degree q x false) ≤ q.a :=
      le_of_not_gt fun hg => ht (single_next S hs hx hg)
    cases c
    · exact (le_max_right _ _).trans hh
    exact (le_max_left _ _).trans hh
  exact ⟨h,fun x hx y hy he => le_of_not_gt fun hg => ht (pair_next S hs h hx hy he hg.le)⟩

end Board
end Barrier.Restrict
