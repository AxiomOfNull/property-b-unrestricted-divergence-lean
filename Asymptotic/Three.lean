module
public import Asymptotic.Targets

@[expose] public section
namespace ErdosAsymptotic
open Finset

/-- Every two-colouring fails and some three-colouring avoids all
monochromatic edges. -/
def ChromaticThree {α : Type*} (H : Finset (Finset α)) : Prop :=
  ¬ PropertyB H ∧ ∃ b : α → Fin 3, ∀ e ∈ H, ∀ j : Fin 3, ∃ x ∈ e, b x ≠ j

theorem three_subfamily {α : Type*} {k : ℕ} (hk : 2 ≤ k)
    {H : Finset (Finset α)} (hu : Uniform k H) (hb : ¬ PropertyB H) :
    ∃ J ⊆ H, ChromaticThree J := by
  classical
  let D := H.powerset.filter fun S => ¬ PropertyB S
  have hd : H ∈ D := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl H),hb⟩
  obtain ⟨J,hj,hmin⟩ := exists_min_image D Finset.card ⟨H,hd⟩
  obtain ⟨hs,hbad⟩ := mem_filter.mp hj
  have hsub := mem_powerset.mp hs
  have hjn : J.Nonempty := by
    by_contra he
    apply hbad
    exact ⟨fun _ => 0,fun e he' => False.elim (he ⟨e,he'⟩)⟩
  obtain ⟨e,he⟩ := hjn
  have hgood : PropertyB (J.erase e) := by
    by_contra hn
    exact (card_erase_lt_of_mem he).not_ge
      (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hsub),hn⟩))
  obtain ⟨b,hb'⟩ := hgood
  have hlarge : 1 < e.card := by rw [hu e (hsub he)]; omega
  obtain ⟨v,hv,_,_,_⟩ := one_lt_card.mp hlarge
  let f : α → Fin 3 := fun x => if x = v then 2 else (b x).castSucc
  refine ⟨J,hsub,hbad,f,?_⟩
  intro S hS j
  by_cases h : j = 2
  · have hc : 1 < S.card := by rw [hu S (hsub hS)]; omega
    have hx : (S.erase v).Nonempty := by
      apply card_pos.mp
      have := card_le_card_sdiff_add_card (s := S) (t := {v})
      rw [sdiff_singleton_eq_erase,card_singleton] at this
      omega
    obtain ⟨x,hx⟩ := hx
    obtain ⟨hn,hm⟩ := mem_erase.mp hx
    refine ⟨x,hm,?_⟩
    rw [h,show f x = (b x).castSucc by simp [f,hn]]
    intro heq
    have hv' := congrArg Fin.val heq
    simp at hv'
    omega
  by_cases h' : S = e
  · subst S
    exact ⟨v,hv,by simpa [f] using Ne.symm h⟩
  obtain ⟨x,hx,hc⟩ := hb' S (mem_erase.mpr ⟨h',hS⟩) (if j = 0 then 1 else 0)
  refine ⟨x,hx,?_⟩
  unfold f
  split
  · exact Ne.symm h
  · split at hc <;> rw [hc] <;> intro hj' <;> subst j <;> contradiction

theorem bound901_iff_three (c : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    Bound901 c k ↔ ∀ {α : Type} (H : Finset (Finset α)),
      Uniform k H → ChromaticThree H → c * scale k ≤ (H.card : ℝ) := by
  constructor
  · exact fun h _ H hu ht => h H hu ht.1
  intro h α H hu hb
  obtain ⟨J,hs,hj⟩ := three_subfamily hk hu hb
  exact (h J (fun e he => hu e (hs he)) hj).trans (Nat.cast_le.mpr (card_le_card hs))

end ErdosAsymptotic
