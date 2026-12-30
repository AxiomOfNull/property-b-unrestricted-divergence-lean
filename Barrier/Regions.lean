import Barrier.Detected
import Barrier.ScreenIntegral

noncomputable section
namespace Barrier.Arena
open Finset ErdosAsymptotic.Exchange ErdosAsymptotic.Colour
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

open Rows
open scoped Classical
variable {D L : ℕ} [NeZero D] {A : Arena V I} {c : Bool} {b : I} {s j : ℕ}
    {P : I → Prop} {x : V → Fin D} {M : System V (Fin D) I}
    {a v : V}

variable {F : Finset V} {g : ℕ} {r : V → ℕ}
def fourthFrame (s j g : ℕ) (β : ℝ) : Frame :=
  { ordinary s j g with extra := some β }

def prescribedFrame (s j g : ℕ) (first : Bool) : Frame :=
  { ordinary s j g with
    t := if first then s+1+(j-1)*g else s
    j := if first then j-1 else 0
    c := if first then s+1 else s+1-(j-1)*g }

theorem prescribed_region (h : A.Prescribed c b (s+1) j)
    (he : M.edge = A.edge) (ht : stamp M x = A.time c) (hr : A.rows c ⊆ M.rows)
    (hm : minAt M (A.edge b) (s+1) x) (hj : 100 < j) :
    ∃ first, (prescribedFrame s j A.step first).event M (A.edge b) r x := by
  obtain ⟨a,ha,hl,l,hh,hp⟩ := preset h he ht hr
  have h₁ := caught_of_min hm (a:=a) (fun i => (hl i).2)
  rcases hh with ⟨rfl,hj'⟩|rfl
  · refine ⟨true, a,ha,fun i => (hl i).1,?_,hp⟩
    exact ⟨hm,(hj'.resolve_left hj.ne').le,h₁.2.2⟩
  exact ⟨false,a,ha,fun i => (hl i).1,h₁,hp⟩

theorem ordinary_region (h : A.Prescribed c b (s+1) j)
    (he : M.edge = A.edge) (ht : stamp M x = A.time c) (hr : A.rows c ⊆ M.rows)
    (hm : minAt M (A.edge b) (s+1) x) :
    (ordinary s j A.step).event M (A.edge b) r x := by
  obtain ⟨a,v,ha,hv,hh,_⟩ := h
  have h₁ (i) : a i ∈ A.edge b ∧ stamp M x (a i) ≤ s+1+j*A.step := by
    rw [ht];exact mem_filter.mp (hh i).1
  refine ⟨a,ha,fun i => (h₁ i).1,caught_of_min hm (a:=a) (fun i => (h₁ i).2),v,hv,?_⟩
  intro i
  simp only [Frame.l,ordinary,ite_self]
  exact (hh i).clock he ht (fun i hi _ => hr hi) (Or.inl (mem_filter.mp (hh i).1).2)

def fourthIndex : Option (Fin 3) → Fin 4
  | none => 0
  | some i => i.succ

theorem fourth_injective : Function.Injective fourthIndex := by
  intro a b he
  cases a <;> cases b <;> simp [fourthIndex] at he ⊢ <;> first | assumption | exact (Fin.succ_ne_zero _) he.symm

theorem fourth_region {β : ℝ} (hm : minAt M F (s+1) x)
    (h : Packed M F (s+1-j*g) (s+1+j*g) g 4 x)
    (ho : Opportunity M F r (s+1+j*g) g x ≤ β) :
    (fourthFrame s j g β).event M F r x := by
  obtain ⟨a,hi,ha,v,hv,ht⟩ := h
  refine ⟨a ∘ fourthIndex,hi.comp fourth_injective,fun i => (ha _).1,?_,
    ho,v ∘ fourthIndex,hv.comp fourth_injective,fun i => ht _⟩
  refine ⟨hm,empty_previous hm,?_⟩
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  exact (ha _).2

end Barrier.Arena
