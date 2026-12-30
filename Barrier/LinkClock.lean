import Barrier.Level
import Barrier.Fourth

noncomputable section
namespace Barrier.Arena
open Finset ErdosAsymptotic.Exchange ErdosAsymptotic.Colour
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

open Rows
variable {D : ℕ} [NeZero D] {A : Arena V I} {c : Bool} {b : I} {s j : ℕ}
    {P : I → Prop} {x : V → Fin D} {M : System V (Fin D) I}
    {a v : V}

theorem Link.peak (h : A.Link c b P a v)
    (he : M.edge = A.edge) (ht : stamp M x = A.time c)
    (hr : ∀ i ∈ A.rows c, P i → i ∈ M.rows)
    {d l : ℕ} (hg : d < A.time c v) (hl : A.time c a ≤ l ∨ A.time c v ≤ l) :
    Peak M (A.edge b) d l a v x := by
  obtain ⟨_,i,hi,hp,hc,hm,hh⟩ := h
  obtain ⟨hne,hv⟩ := mem_erase.mp hm
  have ho : v ∉ A.edge b := fun he' =>
    hne (mem_singleton.mp (hc ▸ (show v ∈ A.edge i ∩ A.edge b from mem_inter.mpr ⟨hv,he'⟩)))
  unfold Peak contact
  rw [ht,he]
  refine ⟨hg,ho,i,hr i hi hp,hc,hv,fun z hz ho' hn => ?_⟩
  have ha : z ≠ a := fun eq => ho' (eq.symm ▸ (mem_inter.mp
    (show a ∈ A.edge i ∩ A.edge b from hc.symm ▸ mem_singleton_self a)).2)
  obtain ⟨h₁,h₂⟩ := hh z (mem_erase.mpr ⟨ha,hz⟩) hn
  exact ⟨h₁,by omega⟩

theorem Ticket.clock (h : A.Ticket c b s j P a v)
    (he : M.edge = A.edge) (ht : stamp M x = A.time c)
    (hr : ∀ i ∈ A.rows c, P i → i ∈ M.rows)
    {l : ℕ} (hl : A.time c a ≤ l ∨ (A.time c v ≤ l ∧ l ≤ s+j*A.step)) :
    TicketAt M (A.edge b) (s-j*A.step) l (s+j*A.step) A.step a v x := by
  obtain ⟨_,hh,hp,hs⟩ := h
  refine ⟨hp.peak he ht hr hh (by omega),?_⟩
  rw [ht]
  intro hv
  obtain ⟨W,hw,h₀⟩ := hs hv
  refine ⟨W,hw,fun z hz => ?_⟩
  obtain ⟨hz₁,hz₂,hz₃⟩ := h₀ z hz
  exact ⟨hz₁,hz₂.peak he ht hr (by omega) (Or.inl (by omega)),hz₃⟩

def Packed (M : System V (Fin D) I) (F : Finset V) (d u g k : ℕ) (x : V → Fin D) :=
  ∃ a : Fin k → V, Function.Injective a ∧
    (∀ i, a i ∈ F ∧ stamp M x (a i) ≤ u) ∧ Long M F d u g (fun _ => u) a x

theorem packed {k : ℕ} (h : Bundle (A.Ticket c b s j P) k)
    (he : M.edge = A.edge) (ht : stamp M x = A.time c)
    (hr : ∀ i ∈ A.rows c, P i → i ∈ M.rows) :
    Packed M (A.edge b) (s-j*A.step) (s+j*A.step) A.step k x := by
  obtain ⟨a,v,ha,hv,h₀⟩ := h
  refine ⟨a,ha,fun i => ?_,v,hv,fun i =>
    (h₀ i).clock he ht hr (Or.inl (mem_filter.mp (h₀ i).1).2)⟩
  rw [ht];exact mem_filter.mp (h₀ i).1

def Preset (M : System V (Fin D) I) (F : Finset V) (s j g : ℕ) (x : V → Fin D) :=
  ∃ a : Fin 3 → V, Function.Injective a ∧
    (∀ i, a i ∈ F ∧ stamp M x (a i) ≤ s+j*g) ∧
    ∃ l, ((l = s ∧ (j = 100 ∨ (group F (stamp M x) (s+(j-1)*g)).card < j-1)) ∨
      l = s-(j-1)*g) ∧
    Long M F (s-j*g) (s+j*g) g (fun i => if i = 0 then l else s+j*g) a x

theorem preset (h : A.Prescribed c b s j)
    (he : M.edge = A.edge) (ht : stamp M x = A.time c) (hr : A.rows c ⊆ M.rows) :
    Preset M (A.edge b) s j A.step x := by
  obtain ⟨a,v,ha,hv,h₀,htest⟩ := h
  refine ⟨a,ha,fun i => ?_,?_⟩
  · rw [ht];exact mem_filter.mp (h₀ i).1
  have hi : ∃ l, ((l = s ∧ (j = 100 ∨
      (group (A.edge b) (stamp M x) (s+(j-1)*A.step)).card < j-1)) ∨
      l = s-(j-1)*A.step) ∧ (A.time c (a 0) ≤ l ∨ (A.time c (v 0) ≤ l ∧ l ≤ s+j*A.step)) := by
    rcases htest with ⟨hl,hr⟩|hl
    · rw [ht];exact ⟨s,Or.inl ⟨rfl,hl⟩,Or.inl hr.le⟩
    exact ⟨_,Or.inr rfl,Or.inr ⟨hl,by omega⟩⟩
  obtain ⟨l,hl,hh⟩ := hi
  refine ⟨l,hl,v,hv,fun i => (h₀ i).clock he ht (fun i hi _ => hr hi) ?_⟩
  dsimp only
  split
  · subst i;exact hh
  exact Or.inl (mem_filter.mp (h₀ i).1).2

end Barrier.Arena
