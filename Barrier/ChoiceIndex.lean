import Barrier.Targets

/-! Express the list obstruction using the least list size for which
every assignment admits a choice on a numbered graph. -/
noncomputable section
namespace Independent
open Barrier ErdosAsymptotic Finset SimpleGraph

variable {V : Type} (G : SimpleGraph V)

def chooses (k : ℕ) : Prop :=
  ∀ (A : Type) (L : V → Finset A), (∀ v, (L v).card = k) →
    ∃ f : V → A, (∀ v, f v ∈ L v) ∧ ∀ x y, G.Adj x y → f x ≠ f y

def choiceNumber : ℕ := sInf {k | chooses G k}

theorem upward {k n : ℕ} (h : chooses G k) (hle : k ≤ n) : chooses G n := by
  intro A L hl
  have sub (v) : ∃ T ⊆ L v, T.card = k := exists_subset_card_eq ((hl v).symm ▸ hle)
  choose T hT hT' using sub
  obtain ⟨f,hf,hp⟩ := h A T hT'
  exact ⟨f,fun v => hT v (hf v),hp⟩

theorem choices_nonempty [Fintype V] : {k | chooses G k}.Nonempty := by
  classical
  refine ⟨Fintype.card V+1,?_⟩
  intro A L hl
  by_cases hv : Nonempty V
  · obtain ⟨v⟩ := hv
    obtain ⟨a,_⟩ := card_pos.mp (show 0 < (L v).card by rw [hl];omega)
    have aux (s : Finset V) : ∃ f : V → A, (∀ x ∈ s, f x ∈ L x) ∧
        ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → f x ≠ f y := by
      induction s using Finset.induction_on with
      | empty => exact ⟨fun _ => a,by simp⟩
      | @insert z s hz ih =>
        obtain ⟨f,hf,hp⟩ := ih
        have hsub : ¬ L z ⊆ s.image f := by
          intro he
          have hc := (card_le_card he).trans (card_image_le.trans (card_le_univ s))
          rw [hl] at hc
          omega
        obtain ⟨d,hd,hd'⟩ := not_subset.mp hsub
        have ht (x) (hx : x ∈ s) : d ≠ f x := fun hh => hd' (mem_image.mpr ⟨x,hx,hh.symm⟩)
        have hn (x) (hx : x ∈ s) : x ≠ z := fun eq => hz (eq ▸ hx)
        refine ⟨fun x => if x = z then d else f x,?_,?_⟩
        · intro x hx
          rcases mem_insert.mp hx with rfl | hx
          · simpa using hd
          simpa [hn x hx] using hf x hx
        intro x hx y hy he
        rcases mem_insert.mp hx with hxz|hxs <;> rcases mem_insert.mp hy with hyz|hys
          <;> try subst x
        all_goals try subst y
        · exact (he.ne rfl).elim
        · simpa [hn y hys] using ht y hys
        · simpa [hn x hxs] using (ht x hxs).symm
        simpa [hn x hxs,hn y hys] using hp x hxs y hys he
    obtain ⟨f,hf,hp⟩ := aux univ
    exact ⟨f,fun x => hf x (mem_univ _),fun x y => hp x (mem_univ _) y (mem_univ _)⟩
  have : IsEmpty V := not_nonempty_iff.mp hv
  exact ⟨isEmptyElim,fun x => isEmptyElim x,fun x => isEmptyElim x⟩

theorem threshold [Fintype V] (n : ℕ) : n < choiceNumber G ↔ ¬ chooses G n := by
  constructor
  · exact fun h hn => h.not_ge (Nat.sInf_le (show n ∈ {k | chooses G k} from hn))
  intro h
  exact lt_of_not_ge fun hle => h (upward G (Nat.sInf_mem (choices_nonempty G)) hle)

end Independent
