import Barrier.PairDrift

noncomputable section
namespace Barrier.Restrict
open Real Finset ErdosAsymptotic.Grid
variable {V I : Type} [DecidableEq V] [Fintype I]

theorem Response.total_bounds {s p l r : Side I} {z : ℝ} (h : Response z s p l r)
    (ht : total s ≤ 1) : total l ≤ 2 ∧ total r ≤ 2 := by
  have h₀ : total l + total r ≤ 2*total s := by
    unfold total
    rw [← sum_add_distrib,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rcases h.rule i with ⟨_,ha,_⟩|⟨_,ha,hb,_⟩
    · exact ha
    rw [ha,hb,add_zero]
  have h₁ : 0 ≤ total l := sum_nonneg fun i _ => l.nn i
  have h₂ : 0 ≤ total r := sum_nonneg fun i _ => r.nn i
  constructor <;> linarith

namespace Board
variable {q : Rates} (S : Position q V I)
def rank := S.val.fresh.card
def Next : Prop := ∃ P L R : Position q V I, ∃ z, rank P < rank S ∧ rank L < rank S ∧
  rank R < rank S ∧ Step q.θ (q.a/(8*q.θ)) z (node q S) (node q P) (node q L) (node q R)

def safe (q : Rates) (s : Board V I) := ∀ c, total (s.side q.z c) ≤ 1
def degree (q : Rates) (s : Board V I) (x : V) (c : Bool) :=
  through (s.side q.z c) (s.hit x)
def pairMass (q : Rates) (s : Board V I) (x y : V) (c : Bool) :=
  through (s.side q.z c) (fun i => s.hit x i ∧ s.hit y i)
def light (q : Rates) (s : Board V I) := ∀ x ∈ s.fresh, ∀ c, s.degree q x c ≤ q.a
def sparse (q : Rates) (s : Board V I) := ∀ x ∈ s.fresh, ∀ y ∈ s.fresh, x ≠ y →
  s.pairMass q x y true + s.pairMass q x y false ≤ q.d

theorem single_next (hs : S.val.safe q) {x : V} (hx : x ∈ S.val.fresh)
    (ha : q.a < max (S.val.degree q x true) (S.val.degree q x false)) : Next S := by
  let P : Position q V I := ⟨S.val.keep x false,S.property.1.keep hx false,S.property.2⟩
  have good (b : Bool) : (S.val.paint x b).legal q := by
    refine ⟨S.property.1.paint hx b,fun c => ?_⟩
    have hh := ((S.val.single q.z x c).response (z:=1) one_pos).total_bounds (hs c)
    cases b <;> cases c
    · exact hh.1
    · exact hh.2
    · exact hh.2
    · exact hh.1
  let L : Position q V I := ⟨S.val.paint x true,good true⟩
  let R : Position q V I := ⟨S.val.paint x false,good false⟩
  let z := max (S.val.degree q x true) (S.val.degree q x false)/2
  have hcard := card_erase_lt_of_mem hx
  refine ⟨P,L,R,z,hcard,hcard,hcard,?_⟩
  have he := q.positive
  have hz : q.a/2 < z := by unfold z; linarith
  have hm : 4*q.θ*(q.a/(8*q.θ)) ≤ z := by
    rw [show 4*q.θ*(q.a/(8*q.θ)) = q.a/2 by field_simp;ring]
    exact hz.le
  refine single_step (S:=node q S) (P:=node q P) (L:=node q L) (R:=node q R) (z:=z)
    (S.val.single q.z x true) (S.val.single q.z x false) (hs true) (hs false)
    rfl (by linarith [q.point]) hm he (by linarith [q.small]) S.val.mark ?_
  have hp : P.val.mark = fun i j => S.val.mark i j ∨ S.val.hit x i ∧ S.val.hit x j :=
    mark_keep _ _ _
  have hl : L.val.mark = S.val.mark := mark_paint hx true
  have hr : R.val.mark = S.val.mark := mark_paint hx false
  rw [← hp,residue,residue,← hl, residue,hl,← hr,residue]
  have h₁ : avg q.θ (P.val.bill q true) (L.val.bill q true) (R.val.bill q true) ≤
      S.val.bill q true := single_drift S.property.1 x true
  have h₂ : avg q.θ (P.val.bill q false) (R.val.bill q false) (L.val.bill q false) ≤
      S.val.bill q false := single_drift S.property.1 x false
  unfold avg at h₁ h₂ ⊢
  linarith only [h₁,h₂,sq_nonneg z]

end Board
end Barrier.Restrict
