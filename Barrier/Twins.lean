import Barrier.CoverRank

noncomputable section
namespace Barrier.ShortCut
open Finset ErdosAsymptotic.Grid Real Plant
open scoped Classical
variable {V I C : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Rows Factory Restrict
variable (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R l : ℕ} [NeZero (size n k)] {a A η X B g : ℝ}



variable {s t : ℕ} {F : Finset V} {d : ℝ}


open ErdosAsymptotic.Colour


open Arena
def twins (G : Arena V I) (c : Bool) (m : ℕ) :=
  ∃ i : G.Job c, ∃ v ∈ G.edge i.val, ∃ w ∈ G.edge i.val, w ≠ v ∧
    G.blocked c v ∧ G.blocked c w ∧ G.cut c - m*G.step < G.time c v ∧
      G.cut c - m*G.step < G.time c w

def urgent (G : Arena V I) (r : V → ℕ) (c : Bool) (m : ℕ) (d n : ℝ) :=
  immediate G r c m d n ∨ twins G (!c) m

theorem obstacle_split (G : Arena V I) (m : ℕ) (hm : m ≤ 2*G.J)
    (hsize : ∀ i ∈ G.rows c, 1 < (G.edge i).card) (ho : G.Obstacle c) :
    G.Jam c (G.cut c - m*G.step) ∨ twins G c m := by
  obtain ⟨i,hi⟩ := ho
  let F := G.edge i.val
  have h₀ : 1 < F.card := hsize _ i.property.1
  obtain ⟨v,hv,hmv⟩ := exists_max_image F (G.time c) (card_pos.mp (by omega))
  have he : G.time c v = G.last c i :=
    le_antisymm (le_sup (f:=G.time c) hv) (Finset.sup_le hmv)
  have ht : topTwo i v := ⟨v,hv,he,fun z hz _ => hmv z hz⟩
  have hb : G.blocked c v := (hi v hv ht).resolve_right (by rw [← he];omega)
  obtain ⟨w,hw,hmw⟩ := exists_max_image (F.erase v) (G.time c)
    (card_pos.mp (by rw [card_erase_of_mem hv];omega))
  obtain ⟨hne,hw'⟩ := mem_erase.mp hw
  have hu : topTwo i w := ⟨v,hv,he,fun z hz hh => hmw z (mem_erase.mpr ⟨hh,hz⟩)⟩
  by_cases hx : G.time c w ≤ G.cut c - m*G.step
  · exact Or.inl ⟨i,w,v,hw',hv,hu,ht,hx,hb⟩
  have hl : G.time c v ≤ G.cut c := (G.exactCut c v).mpr (i.property.2 _ hv)
  have hw'' := hmv w hw'
  have hd := Nat.mul_le_mul_right G.step hm
  exact Or.inr ⟨i,v,hv,w,hw',hne,hb,
    (hi w hw' hu).resolve_right (by omega),by omega,by omega⟩

omit [Fintype V] [Fintype I] [NeZero (size n k)] in
theorem warning_mono (M : System V (Fin (size n k)) I) (r : V → ℕ) (F : Finset V)
    {x : V → Fin (size n k)} (h : warning M r F s t d n x) {u : ℕ} (htu : t ≤ u) :
    warning M r F s u d n x := by
  have hs : tails M F t x ⊆ tails M F u x := by
    intro v hv
    obtain ⟨hv,j,hj,hc,hr⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hv,j,hj,hc,fun y hy hy' => (hr y hy hy').trans htu⟩
  refine ⟨h.1,?_⟩
  rcases h.2 with he|⟨hh,v,hv,w,hw,h₁,h₂⟩
  · exact Or.inl (he.trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _)))
  exact Or.inr ⟨hh,v,hs hv,w,erase_subset_erase _ hs hw,h₁.trans htu,h₂.trans htu⟩

end Barrier.ShortCut
