import Barrier.ClippedTicket
import Barrier.RankFrame

noncomputable section
namespace Barrier.Arena
open Finset ErdosAsymptotic.Exchange ErdosAsymptotic.Colour
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

open Rows
open scoped Classical
variable {D L : ℕ} [NeZero D] {A : Arena V I} {c : Bool} {b : I} {s j : ℕ}
    {P : I → Prop} {x : V → Fin D} {M : System V (Fin D) I}
    {a v : V}

def ordinary (s j g : ℕ) : Frame :=
  ⟨s,s,s+1+j*g,0,s+1-j*g,g,s+1+j*g,none⟩

def Observed (E : I → Finset V) (U : Finset I) (F : Finset V) (L s j g : ℕ)
    (y : V → Fin (L+2)) :=
  ∃ (A : Arena V I) (c : Bool) (b : I) (P : I → Prop),
    A.edge = E ∧ A.edge b = F ∧ A.step = g ∧ A.cut c ≤ L ∧
    (∀ i ∈ A.rows c, P i → i ∈ U) ∧
    (∀ v, Sign.stop L (A.time c v) = y v) ∧
    ((∀ v ∈ F, s+1 ≤ A.time c v) ∧ ∃ v ∈ F, A.time c v = s+1) ∧
    Bundle (A.Ticket c b (s+1) j P) 3

theorem empty_previous {F : Finset V} (h : minAt M F (s+1) x) :
    (group F (stamp M x) s).card ≤ 0 := by
  have he : group F (stamp M x) s = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv =>
    (show s < stamp M x v from h.1 v (mem_filter.mp hv).1).not_ge (mem_filter.mp hv).2
  simp [he]

theorem caught_of_min {F : Finset V} (h : minAt M F (s+1) x)
    {k u : ℕ} {a : Fin k → V} (ha : ∀ i, stamp M x (a i) ≤ u) :
    Caught M F s s u 0 (univ.image a) x := by
  refine ⟨h,empty_previous h,?_⟩
  intro v hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  exact ha i

theorem observed_event {F : Finset V} {g : ℕ} (r : V → ℕ)
    (hu : s+1+j*g ≤ L)
    (hy : Observed M.edge M.rows F L s j g (Sign.readout L M.time x)) :
    (ordinary s j g).event M F r x := by
  obtain ⟨A,c,b,P,he,rfl,rfl,hc,hr,ht,hm,a,v,ha,hv,h⟩ := hy
  have ht' : sameView A c L M x := ht
  have h₁ := min_copy ht' (by omega : s+1 ≤ L) _ hm
  have h₂ (i) : stamp M x (a i) ≤ s+1+j*A.step := by
    have hh := (mem_filter.mp (h i).1).2
    rw [exact_time ht' (hh.trans hu)];exact hh
  change Triple M (A.edge b) (s+1-j*A.step) A.step s s (s+1+j*A.step) 0 (ordinary s j A.step).l x
  refine ⟨a,ha,fun i => (mem_filter.mp (h i).1).1,caught_of_min h₁ h₂,v,hv,?_⟩
  intro i
  simp only [Frame.l,ordinary,ite_self]
  exact (h i).clipped hc he.symm ht' hr

end Barrier.Arena
