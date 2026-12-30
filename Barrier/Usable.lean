import Barrier.Greedy

noncomputable section
namespace Barrier.Arena
open Finset ErdosAsymptotic.Exchange ErdosAsymptotic.Colour
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

variable {A : Arena V I} {c : Bool} {f : A.Assignment c}
    {b : I} {s j : ℕ} {y : A.Job c → V}

def Link (A : Arena V I) (c : Bool) (b : I) (allow : I → Prop) (x v : V) :=
  A.time c v ≤ A.cut c ∧ ∃ i ∈ A.rows c, allow i ∧ A.edge i ∩ A.edge b = {x} ∧ v ∈ (A.edge i).erase x ∧
    ∀ w ∈ (A.edge i).erase x, w ≠ v → A.time c w < A.time c v ∧ A.time c w ≤ A.time c x

def Ticket (A : Arena V I) (c : Bool) (b : I) (s j : ℕ) (allow : I → Prop) (x v : V) :=
  x ∈ group (A.edge b) (A.time c) (s+j*A.step) ∧
  s-j*A.step < A.time c v ∧ A.Link c b allow x v ∧
  (s+j*A.step < A.time c v →
    ∃ D : Finset V, v ∈ D ∧ ∀ w ∈ D, s+j*A.step < A.time c w ∧
      A.Link c b allow x w ∧ A.time c w ≤ s+j*A.step + A.step*(160*D.card))

theorem Contest.link (h : Contest f b s j y) (P : I → Prop)
    {i : A.Job c} (hi : f.dest i ∈ group (A.edge b) (A.time c) (s+j*A.step)) (hp : P i.val) :
    A.Link c b P (f.dest i) (y i) :=
  ⟨(A.exactCut c _).mpr (i.property.2 _ (mem_erase.mp (h.tail i hi).2.1).2),i.val,i.property.1,hp,(h.tail i hi).1,(h.tail i hi).2.1,(h.tail i hi).2.2.2.1⟩

theorem Contest.short (h : Contest f b s j y) (P : I → Prop)
    {i : A.Job c} (hi : f.dest i ∈ group (A.edge b) (A.time c) (s+j*A.step))
    (hp : P i.val)
    (hs : s+j*A.step < A.time c (y i) → (late f y (s+j*A.step) (f.dest i)).card ≤ 10) :
    A.Ticket c b s j P (f.dest i) (y i) := by
  refine ⟨hi,(h.tail i hi).2.2.1,h.link P hi hp,fun ha =>
    ⟨{y i},mem_singleton_self _,fun v hv => ?_⟩⟩
  rw [mem_singleton.mp hv,card_singleton]
  refine ⟨ha,h.link P hi hp,?_⟩
  classical
  have hb := h.deadline (v:=y i) hi (mem_filter.mpr ⟨mem_univ _,ha,i,rfl,rfl⟩)
  exact hb.trans (Nat.add_le_add_left (by
    have := Nat.mul_le_mul_left (16*A.step) (hs ha)
    nlinarith) _)

theorem Contest.large (h : Contest f b s j y) (P : I → Prop) {x : V}
    (hx : x ∈ group (A.edge b) (A.time c) (s+j*A.step))
    (D : Finset V) (hd : D.card ≤ 5)
    (hl : 10 < (late f y (s+j*A.step) x).card) :
    ∃ v, v ∉ D ∧ (A.Ticket c b s j P x v ∨ A.Ticket c b s j (fun i => ¬P i) x v) := by
  classical
  let u := s+j*A.step
  let Z := late f y u x
  have pick (Q : I → Prop) (W : Finset V) (hw : W ⊆ Z)
      (hq : ∀ v ∈ W, A.Link c b Q x v) (hc : Z.card ≤ 2*W.card) :
      ∃ v, v ∉ D ∧ A.Ticket c b s j Q x v := by
    have hh : 10 < Z.card := hl
    have hne : ¬ W ⊆ D := fun he => by have := card_le_card he;omega
    obtain ⟨v,hv,hv'⟩ := not_subset.mp hne
    have high (w) (hm : w ∈ W) : u < A.time c w := (mem_filter.mp (hw hm)).2.1
    refine ⟨v,hv',hx,lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.le_add_right _ _))
      (high _ hv),hq _ hv,fun _ => ⟨W,hv,fun w hm => ⟨high _ hm,hq _ hm,?_⟩⟩⟩
    refine (h.deadline hx (hw hm)).trans (Nat.add_le_add_left ?_ _)
    change 16*A.step*Z.card ≤ _
    have := Nat.mul_le_mul_left (16*A.step) hc
    nlinarith
  let H := A.Link c b P x
  have ht : (Z.filter H).card + (Z.filter (fun v => ¬H v)).card = Z.card :=
    card_filter_add_card_filter_not H
  by_cases ha : Z.card ≤ 2*(Z.filter H).card
  · obtain ⟨v,hv,hh⟩ := pick P _ (filter_subset H Z) (fun _ hv => (mem_filter.mp hv).2) ha
    exact ⟨v,hv,Or.inl hh⟩
  have ho (v) (hv : v ∈ Z.filter (fun w => ¬ H w)) : A.Link c b (fun i => ¬ P i) x v := by
    obtain ⟨hz,hn⟩ := mem_filter.mp hv
    obtain ⟨i,hi,hy⟩ := (mem_filter.mp hz).2.2
    subst v
    subst x
    exact h.link _ hx (fun hp => hn (h.link P hx hp))
  obtain ⟨v,hv,hh⟩ := pick _ _ (filter_subset _ _) ho (by omega)
  exact ⟨v,hv,Or.inr hh⟩

theorem Contest.usable (h : Contest f b s j y) (P : I → Prop) :
    Bundle (A.Ticket c b s j P) 4 ∨ Bundle (A.Ticket c b s j (fun i => ¬ P i)) 3 := by
  classical
  apply split_six
  intro L D hl hd
  obtain ⟨i,hi,hx,hy⟩ := h.extend6 L D (by omega) (by omega)
  by_cases hc : (late f y (s+j*A.step) (f.dest i)).card ≤ 10
  · refine ⟨f.dest i,y i,hx,hy,?_⟩
    by_cases hp : P i.val
    · exact Or.inl (h.short _ hi hp (fun _ => hc))
    exact Or.inr (h.short _ hi hp (fun _ => hc))
  obtain ⟨v,hv,hh⟩ := h.large P hi D hd (lt_of_not_ge hc)
  exact ⟨_,v,hx,hv,hh⟩

end Barrier.Arena
