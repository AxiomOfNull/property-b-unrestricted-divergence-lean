module
public import Asymptotic.Experiment
public import Asymptotic.Targets

@[expose] public section
namespace ErdosAsymptotic.Colour
open Finset Exchange

variable {V : Type} [DecidableEq V] {H : Finset (Finset V)} {B : Finset V}
  {a b J s step : ℕ} {t : V → ℕ}

def tails (H : Finset (Finset V)) (B : Finset V) (x : V) :=
  (H.filter fun A => A ∩ B = {x}).image fun A => A.erase x

theorem tails_disjoint {S : Finset V} {x : V} (h : S ∈ tails H B x) :
    Disjoint S B := by
  obtain ⟨A,ha,rfl⟩ := mem_image.mp h
  intro X hX hB y hy
  obtain ⟨hne,hm⟩ := mem_erase.mp (hX hy)
  have hi := mem_inter.mpr ⟨hm,hB hy⟩
  rw [(mem_filter.mp ha).2] at hi
  exact (hne (mem_singleton.mp hi)).elim

def group (B : Finset V) (t : V → ℕ) (u : ℕ) := B.filter fun x => t x ≤ u

/-- Active positive rows indexed by their edge and a latest point.
For injective ranks that point is unique. -/
structure Row (H : Finset (Finset V)) (t : V → ℕ) (a b : ℕ) where
  edge : Finset V
  last : V
  pos : edge ∈ H
  mem : last ∈ edge
  top : ∀ x ∈ edge, t x ≤ t last
  lo : a < t last
  hi : t last ≤ b

def legal (J step : ℕ) (r : Row H t a b) (x : V) : Prop :=
  x ∈ r.edge ∧ a < t x ∧ t r.last ≤ t x + 2*J*step ∧
  ∀ z ∈ r.edge, z ≠ r.last → t z ≤ t x

omit [DecidableEq V] in
theorem self_legal (J step : ℕ) (r : Row H t a b) : legal J step r r.last :=
  ⟨r.mem,r.lo,Nat.le_add_right _ _,fun x hx _ => r.top x hx⟩

variable [Fintype V]

def Best (J step : ℕ) (cost : V → ℕ) (f : Row H t a b → V) :=
  Optimal (legal J step) (priceAt step t (fun r => t r.last)) cost f

omit [DecidableEq V] in
theorem optimizer (H : Finset (Finset V)) (t : V → ℕ) (a b J step : ℕ) :
    ∃ cost f, Best (H := H) (t := t) (a := a) (b := b) J step cost f := by
  apply exists_optimal (M := 16*step)
  exact fun r => ⟨r.last,self_legal J step r,by simp [priceAt]⟩

structure Triple (H : Finset (Finset V)) (B : Finset V) (t : V → ℕ)
    (s j step : ℕ) (I : Bool) (L Y : Fin 3 → V) : Prop where
  labels : Function.Injective L
  latest : Function.Injective Y
  members : ∀ i, L i ∈ group B t (s+j*step)
  first : I = true → t (L 0) = s
  witness : ∀ i, ∃ S ∈ tails H B (L i), Y i ∈ S ∧ s-j*step < t (Y i) ∧
    (∀ z ∈ S, z ≠ Y i → t z < t (Y i)) ∧ (∀ z ∈ S, z ≠ Y i → t z ≤ t (L i)) ∧
    (i = 0 → I = false → t (Y i) ≤ s-(j-1)*step)
  assigned : ∀ {ι : Type} (p : ι ↪ Fin 3), (∀ i, s+j*step < t (Y (p i))) →
    Trial.Assigned (tails H B ∘ L ∘ p) (L ∘ p) (s+j*step) step t

end ErdosAsymptotic.Colour