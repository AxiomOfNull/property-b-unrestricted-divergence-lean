import Barrier.WitnessSplit
import Barrier.Clip

noncomputable section
namespace Barrier.Arena
open Finset ErdosAsymptotic.Exchange ErdosAsymptotic.Colour
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

open Rows
open scoped Classical
variable {D L : ℕ} [NeZero D] {A : Arena V I} {c : Bool} {b : I} {s j : ℕ}
    {P : I → Prop} {x : V → Fin D} {M : System V (Fin D) I}
    {a v : V}

def sameView (A : Arena V I) (c : Bool) (L : ℕ) (M : System V (Fin D) I) (x : V → Fin D) :=
  ∀ v, Sign.stop L (A.time c v) = Sign.stop L (stamp M x v)

theorem exact_time (ht : sameView A c L M x) {v} (hv : A.time c v ≤ L) :
    stamp M x v = A.time c v := by
  have he := congrArg Fin.val (ht v)
  simp only [Sign.stop] at he;omega

theorem Link.clipped (h : A.Link c b P a v) (hc : A.cut c ≤ L)
    (he : M.edge = A.edge) (ht : sameView A c L M x)
    (hr : ∀ i ∈ A.rows c, P i → i ∈ M.rows)
    {d u : ℕ} (hg : d < A.time c v) (hl : A.time c a ≤ u) :
    Peak M (A.edge b) d u a v x := by
  obtain ⟨hv',i,hi,hp,hi',hm,hh⟩ := h
  obtain ⟨hne,hv⟩ := mem_erase.mp hm
  have ho : v ∉ A.edge b := fun he' =>
    hne (mem_singleton.mp (hi' ▸ (show v ∈ A.edge i ∩ A.edge b from mem_inter.mpr ⟨hv,he'⟩)))
  unfold Peak contact
  rw [he,exact_time ht (hv'.trans hc)]
  refine ⟨hg,ho,i,hr i hi hp,hi',hv,fun z hz ho' hn => ?_⟩
  have ha : z ≠ a := fun eq => ho' (eq.symm ▸ (mem_inter.mp
    (show a ∈ A.edge i ∩ A.edge b from hi'.symm ▸ mem_singleton_self a)).2)
  obtain ⟨h₁,h₂⟩ := hh z (mem_erase.mpr ⟨ha,hz⟩) hn
  rw [exact_time ht (h₁.le.trans (hv'.trans hc))]
  exact ⟨h₁,h₂.trans hl⟩

theorem Ticket.clipped (h : A.Ticket c b s j P a v) (hc : A.cut c ≤ L)
    (he : M.edge = A.edge) (ht : sameView A c L M x)
    (hr : ∀ i ∈ A.rows c, P i → i ∈ M.rows) :
    TicketAt M (A.edge b) (s-j*A.step) (s+j*A.step) (s+j*A.step) A.step a v x := by
  obtain ⟨ha,hh,hp,hs⟩ := h
  have hl := (mem_filter.mp ha).2
  refine ⟨hp.clipped hc he ht hr hh hl,?_⟩
  rw [exact_time ht (hp.1.trans hc)]
  intro hv
  obtain ⟨W,hw,h₀⟩ := hs hv
  refine ⟨W,hw,fun z hz => ?_⟩
  obtain ⟨hz₁,hz₂,hz₃⟩ := h₀ z hz
  rw [exact_time ht (hz₂.1.trans hc)]
  exact ⟨hz₁,hz₂.clipped hc he ht hr (by omega) hl,hz₃⟩

theorem min_copy (ht : sameView A c L M x) (hs : s ≤ L) (F : Finset V)
    (h : (∀ v ∈ F, s ≤ A.time c v) ∧ ∃ v ∈ F, A.time c v = s) :
    minAt M F s x := by
  obtain ⟨hh,v,hv,he⟩ := h
  refine ⟨fun z hz => ?_,v,hv,(exact_time ht (he.le.trans hs)).trans he⟩
  have ht' := congrArg Fin.val (ht z)
  simp only [Sign.stop] at ht'
  have := hh z hz
  change _ ≤ stamp M x z
  omega

end Barrier.Arena
