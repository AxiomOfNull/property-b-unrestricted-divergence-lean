import Barrier.ChoiceIndex
import Barrier.Chromatic

namespace Independent
open Barrier ErdosAsymptotic Finset SimpleGraph

def numberedOrders (k : ℕ) : Set ℕ :=
  {d | ∃ G : SimpleGraph (Fin d), G.Colorable 2 ∧ k < choiceNumber G}

theorem exactly_lists (k : ℕ) : IsLeast (numberedOrders k) (Nlist k) := by
  classical
  constructor
  · obtain ⟨V,A,inst,G,L,⟨b⟩,hu,hb,hV⟩ := order_attained k
    let e : V ≃ Fin (Nlist k) := Fintype.equivFinOfCardEq hV
    let F := G.comap e.symm
    refine ⟨F,⟨SimpleGraph.Coloring.mk (fun v => b (e.symm v))
      (fun {x y} hxy => b.valid hxy)⟩,(threshold F k).mpr ?_⟩
    intro h
    obtain ⟨f,hf,hp⟩ := h A (fun v => L (e.symm v)) (fun _ => hu _)
    have hv {x y} (hxy : G.Adj x y) : F.Adj (e x) (e y) := by simpa [F] using hxy
    exact hb ⟨SimpleGraph.Coloring.mk (fun v => f (e v)) (fun {x y} hxy =>
      hp _ _ (hv hxy)),fun v => by change f (e v) ∈ L v;simpa using hf (e v)⟩
  rintro d ⟨G,hg,hh⟩
  by_contra hle
  apply (threshold G k).mp hh
  intro A L hu
  have ha : ListColorable G L := by
    by_contra hb
    exact hle (Nat.sInf_le (show d ∈ badOrders k from
      ⟨Fin d,A,inferInstance,G,L,hg,hu,hb,Fintype.card_fin d⟩))
  obtain ⟨f,hf⟩ := ha
  exact ⟨f,hf,fun _ _ h => f.valid h⟩

theorem numbered_minima (n : ℕ) (hn : 2 ≤ n) :
    sInf (threeSizes n) = m n ∧ sInf (numberedOrders n) = Nlist n := by
  have eq_min (S : Set ℕ) (a : ℕ) (h : IsLeast S a) : sInf S = a :=
    le_antisymm (Nat.sInf_le h.1) (h.2 (Nat.sInf_mem ⟨a,h.1⟩))
  exact ⟨eq_min _ _ (exactly_three hn),eq_min _ _ (exactly_lists n)⟩

end Independent
