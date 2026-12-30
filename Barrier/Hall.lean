-- Adapted from Asymptotic/Disjoint.lean for four slots.
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Sigma



/-! A deterministic alternative to the random auxiliary colouring for late
witnesses. Hall's condition holds for copies demanding one fourth rounded
down, with a minimum of one. Even identical candidate sets are allowed. -/
namespace Barrier.Four
open Finset
variable {ι α : Type*} [Fintype ι] [DecidableEq α]

def quota (n : ℕ) : ℕ := max 1 (n / 4)

abbrev Token (A : ι → Finset α) := Σ i, Fin (quota (A i).card)

omit [Fintype ι] [DecidableEq α] in
private theorem token_ext {A : ι → Finset α} {a b : Token A}
    (he : a.1 = b.1) (hj : a.2.val = b.2.val) : a = b := by
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := b
  change i = j at he
  subst j
  exact congrArg (fun x => Sigma.mk i x) (Fin.ext hj)

theorem extract (small : Fintype.card ι ≤ 4) (A : ι → Finset α)
    (rep : ι → α) (inj : Function.Injective rep) (hr : ∀ i, rep i ∈ A i) :
    ∃ D : ι → Finset α, (∀ i, D i ⊆ A i) ∧ (∀ i, (D i).card = quota (A i).card) ∧
      Pairwise (fun i j => Disjoint (D i) (D j)) := by
  classical
  let B := fun t : Token A => A t.1
  have hall : ∀ S : Finset (Token A), S.card ≤ (S.biUnion B).card := by
    intro S
    let W := S.biUnion B
    have hs (t : Token A) (ht : t ∈ S) : A t.1 ⊆ W :=
      fun _ hx => mem_biUnion.mpr ⟨t,ht,hx⟩
    have hj (t : Token A) (ht : t ∈ S) : t.2.val < quota W.card := by
      have hh := t.2.isLt
      have hc := card_le_card (hs t ht)
      unfold quota at hh ⊢
      omega
    change S.card ≤ W.card
    by_cases h : W.card < 4
    · refine card_le_card_of_injOn (fun t => rep t.1)
        (fun t ht => hs t ht (hr t.1)) ?_
      intro a ha b hb he
      have h₁ := hj a ha
      have h₂ := hj b hb
      unfold quota at h₁ h₂
      exact token_ext (inj he) (by omega)
    · calc
        _ ≤ (univ (α := ι) ×ˢ range (quota W.card)).card := by
          refine card_le_card_of_injOn (fun t => (t.1,t.2.val))
            (fun t ht => mem_product.mpr ⟨mem_univ _,mem_range.mpr (hj t ht)⟩) ?_
          intro a _ b _ he
          exact token_ext (congrArg Prod.fst he) (congrArg Prod.snd he)
        _ = Fintype.card ι * quota W.card := by rw [card_product,card_univ,card_range]
        _ ≤ 4 * quota W.card := Nat.mul_le_mul_right _ small
        _ ≤ W.card := by unfold quota; omega
  obtain ⟨f,hf,hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' B).mp hall
  let D := fun i => univ.image (fun j : Fin (quota (A i).card) => f ⟨i,j⟩)
  refine ⟨D, ?_, ?_, ?_⟩
  · intro i x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact hmem ⟨i,j⟩
  · intro i
    have hi : Function.Injective (fun j : Fin (quota (A i).card) => f ⟨i,j⟩) := by
      intro a b e
      exact Fin.ext (congrArg (fun t : Token A => t.2.val) (hf e))
    unfold D
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  · intro i j hij
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,he⟩ := mem_image.mp hy
    exact hij (congrArg Sigma.fst (hf he.symm))

end Barrier.Four
