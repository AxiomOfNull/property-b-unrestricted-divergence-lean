import Barrier.SignedRestriction
import Asymptotic.Colour

noncomputable section
namespace Barrier
open Finset ErdosAsymptotic.Exchange

/-- The two orientations share the very same initial coloring. Time in
an orientation increases toward its cut. -/
structure Arena (V I : Type) where
  edge : I → Finset V
  rows : Bool → Finset I
  start : V → Bool
  time : Bool → V → ℕ
  cut : Bool → ℕ
  exactCut : ∀ c x, time c x ≤ cut c ↔ start x = c
  J : ℕ
  step : ℕ
  step_pos : 0 < step

namespace Arena
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    (A : Arena V I) (c : Bool)
open scoped Classical

def demand (i : I) := i ∈ A.rows c ∧ ∀ x ∈ A.edge i, A.start x = c
abbrev Job := {i // A.demand c i}
def blocked (x : V) := ∃ j ∈ A.rows (!c), x ∈ A.edge j ∧
    ∀ y ∈ A.edge j, y ≠ x → A.start y ≠ c

def last (i : A.Job c) := (A.edge i.val).sup (A.time c)
def legal (i : A.Job c) (x : V) :=
  x ∈ A.edge i.val ∧ ¬A.blocked c x ∧ A.last c i ≤ A.time c x + 2*A.J*A.step ∧
    ∃ y ∈ A.edge i.val, A.time c y = A.last c i ∧
      ∀ z ∈ A.edge i.val, z ≠ y → A.time c z ≤ A.time c x

structure Assignment where
  cost : V → ℕ
  dest : A.Job c → V
  opt : Optimal (A.legal c) (priceAt A.step (A.time c) (A.last c)) cost dest

def Ready := ∀ i : A.Job c, ∃ x, A.legal c i x

theorem optimize (h : A.Ready c) : Nonempty (A.Assignment c) := by
  refine (exists_optimal (A.legal c) (priceAt A.step (A.time c) (A.last c))
    (M:=16*A.step+2*A.J*A.step) ?_).elim fun cost hh => ?_
  swap
  · obtain ⟨dest,ho⟩ := hh
    exact ⟨cost,dest,ho⟩
  intro i
  obtain ⟨x,hx⟩ := h i
  refine ⟨x,hx,?_⟩
  unfold priceAt
  have := hx.2.2.1
  omega

variable {A c}
theorem below (i : A.Job c) {x : V} (hx : x ∈ A.edge i.val) : A.time c x ≤ A.last c i :=
  le_sup (f:=A.time c) hx

theorem Assignment.point (f : A.Assignment c) (i : A.Job c) : A.start (f.dest i) = c :=
  i.property.2 _ (f.opt.valid i).1

theorem Assignment.paid (f : A.Assignment c) (i : A.Job c) : 0 < f.cost (f.dest i) := by
  have h := f.opt.paid i
  have := A.step_pos
  unfold priceAt at h
  omega

theorem Assignment.used (f : A.Assignment c) {x : V} (hx : 0 < f.cost x) :
    A.start x = c ∧ ¬ A.blocked c x := by
  obtain ⟨i,rfl⟩ := used_has_row f.opt x hx
  exact ⟨f.point i,(f.opt.valid i).2.1⟩

def flip (F : ∀ c, A.Assignment c) (x : V) : Bool :=
  if 0 < (F (A.start x)).cost x then !(A.start x) else A.start x

/-- c denotes the color of the assignments, not the forbidden sign. -/
structure Failed (A : Arena V I) (c : Bool) (f : A.Assignment c) (b : I) : Prop where
  member : b ∈ A.rows (!c)
  used : ∀ x ∈ A.edge b, A.start x = c → 0 < f.cost x
  two : 2 ≤ ((A.edge b).filter (fun x => A.start x = c)).card

theorem failure (F : ∀ c, A.Assignment c) (b : I) (hb : b ∈ A.rows (!c))
    (hf : ∀ x ∈ A.edge b, flip F x = !c) : Failed A c (F c) b := by
  have hm (x : V) (hx : x ∈ A.edge b) (h : A.start x = c) : 0 < (F c).cost x := by
    have ht := hf x hx
    unfold flip at ht
    rw [h] at ht
    by_contra hn
    rw [ite_eq_right hn] at ht
    cases c <;> contradiction
  refine ⟨hb,hm,?_⟩
  have hex : ∃ x ∈ A.edge b, A.start x = c := by
    by_contra! hn
    let i : A.Job (!c) := ⟨b,hb,fun y hy => by
      have h := hn y hy
      cases c <;> cases he : A.start y <;> simp_all⟩
    let x := (F (!c)).dest i
    have he : A.start x = !c := (F (!c)).point i
    have h := hf x ((F (!c)).opt.valid i).1
    unfold flip at h
    rw [he,ite_eq_left ((F (!c)).paid i),Bool.not_not] at h
    cases c <;> contradiction
  obtain ⟨x,hx,hc⟩ := hex
  have hy : ∃ y ∈ A.edge b, y ≠ x ∧ A.start y = c := by
    by_contra! hn
    exact ((F c).used (hm x hx hc)).2 ⟨b,hb,hx,hn⟩
  obtain ⟨y,hy,hd,hc'⟩ := hy
  exact (show 1 < ((A.edge b).filter (fun x => A.start x = c)).card from
    one_lt_card.mpr ⟨y,mem_filter.mpr ⟨hy,hc'⟩,x,mem_filter.mpr ⟨hx,hc⟩,hd⟩)

end Arena
end Barrier
