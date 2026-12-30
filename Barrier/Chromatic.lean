import Barrier.Targets

namespace Independent
open Barrier ErdosAsymptotic Finset Filter

/-- Proper weak hypergraph colouring. Every edge contains two vertices
receiving different colours. -/
def properWith {V : Type} (H : Finset (Finset V)) (k : ℕ) :=
  ∃ f : V → Fin k, ∀ e ∈ H, ∃ x ∈ e, ∃ y ∈ e, f x ≠ f y

theorem proper_two {V : Type} (H : Finset (Finset V)) : properWith H 2 ↔ PropertyB H := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨f,fun e he c => ?_⟩
    obtain ⟨x,hx,y,hy,hne⟩ := hf e he
    by_cases h : f x = c
    · exact ⟨x,hx,h⟩
    exact ⟨y,hy,by omega⟩
  rintro ⟨f,hf⟩
  refine ⟨f,fun e he => ?_⟩
  obtain ⟨x,hx,ha⟩ := hf e he 0
  obtain ⟨y,hy,hb⟩ := hf e he 1
  exact ⟨x,hx,y,hy,by omega⟩

/-- An optimal obstruction becomes two-colourable on deletion of any
edge. Give one vertex of the missing edge a new third colour. -/
theorem three_at_minimum {V : Type} {H : Finset (Finset V)} {n : ℕ}
    (hn : 2 ≤ n) (hu : Uniform n H) (hb : ¬ PropertyB H) (he : H.card = m n) :
    properWith H 3 := by
  classical
  have hne : H.Nonempty := by
    by_contra h
    exact hb ⟨fun _ => 0,fun e he => (h ⟨e,he⟩).elim⟩
  obtain ⟨E,hE⟩ := hne
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < E.card by rw [hu E hE];omega)
  have hh : PropertyB (H.erase E) := by
    by_contra h
    have hz : (H.erase E).card ∈ badSizes n :=
      ⟨V,H.erase E,fun e he => hu e (mem_erase.mp he).2,h,rfl⟩
    have hle : m n ≤ (H.erase E).card := Nat.sInf_le hz
    exact (card_erase_lt_of_mem hE).not_ge (he.le.trans hle)
  obtain ⟨b,hb'⟩ := (proper_two _).mpr hh
  let f (x : V) : Fin 3 := if x = v then 2 else (b x).castSucc
  refine ⟨f,fun e he => ?_⟩
  by_cases hm : v ∈ e
  · obtain ⟨y,hy,hny⟩ := exists_mem_ne (show 1 < e.card by rw [hu e he];omega) v
    refine ⟨v,hm,y,hy,?_⟩
    simp [f,hny]
    intro eq
    have hh := congrArg Fin.val eq
    simp at hh
    omega
  have h₁ : e ≠ E := by intro heq;exact hm (heq.symm ▸ hv)
  obtain ⟨x,hx,y,hy,hne⟩ := hb' e (mem_erase.mpr ⟨h₁,he⟩)
  have hx' : x ≠ v := fun eq => hm (eq ▸ hx)
  have hy' : y ≠ v := fun eq => hm (eq ▸ hy)
  refine ⟨x,hx,y,hy,?_⟩
  simp only [f,ite_eq_right hx',ite_eq_right hy']
  intro eq
  have hh := congrArg Fin.val eq
  exact hne (Fin.ext hh)

def threeSizes (n : ℕ) : Set ℕ :=
  {d | ∃ (V : Type) (H : Finset (Finset V)), (∀ e ∈ H, e.card = n) ∧
    properWith H 3 ∧ ¬ properWith H 2 ∧ H.card = d}

theorem exactly_three {n : ℕ} (hn : 2 ≤ n) : IsLeast (threeSizes n) (m n) := by
  obtain ⟨V,H,hu,hb,he⟩ := m_attained n
  refine ⟨⟨V,H,hu,three_at_minimum hn hu hb he,mt (proper_two H).mp hb,he⟩,?_⟩
  rintro d ⟨W,F,hF,_,hf,hd⟩
  exact Nat.sInf_le (show d ∈ badSizes n from ⟨W,F,hF,mt (proper_two F).mpr hf,hd⟩)

end Independent
