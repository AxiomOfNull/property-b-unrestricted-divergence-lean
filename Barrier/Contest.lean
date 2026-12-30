import Barrier.SignedFailure

noncomputable section
namespace Barrier.Arena
open Finset ErdosAsymptotic.Exchange ErdosAsymptotic.Colour
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

variable {A : Arena V I} {c : Bool} {f : A.Assignment c}
variable (f : A.Assignment c) (b : I) (s j : ℕ)

/-- A qualifying group in a common optimum. Each exposed alternative
is an actual exterior maximum. -/
structure Contest (y : A.Job c → V) : Prop where
  level : 100 ≤ j
  many : j ≤ (group (A.edge b) (A.time c) (s+j*A.step)).card
  spent : ∀ x ∈ group (A.edge b) (A.time c) (s+j*A.step), 0 < f.cost x
  tail : ∀ i, f.dest i ∈ group (A.edge b) (A.time c) (s+j*A.step) →
    A.edge i.val ∩ A.edge b = {f.dest i} ∧
    y i ∈ (A.edge i.val).erase (f.dest i) ∧ s-j*A.step < A.time c (y i) ∧
    (∀ v ∈ (A.edge i.val).erase (f.dest i), v ≠ y i →
      A.time c v < A.time c (y i) ∧ A.time c v ≤ A.time c (f.dest i)) ∧
    A.legal c i (y i) ∧ A.last c i ≤ A.time c (y i) + 2*j*A.step ∧
    A.last c i = max (A.time c (f.dest i)) (A.time c (y i))

variable {f b s j} {y : A.Job c → V}

theorem Contest.alternate (h : Contest f b s j y) (i : A.Job c)
    (hi : f.dest i ∈ group (A.edge b) (A.time c) (s+j*A.step)) :
    A.legal c i (y i) ∧ A.last c i ≤ A.time c (y i) + 2*j*A.step :=
  ⟨(h.tail i hi).2.2.2.2.1,(h.tail i hi).2.2.2.2.2.1⟩

/-- A greedy extension rule. Avoid up to six old labels and six old
maxima simultaneously. No matching theorem or extra randomization. -/
theorem Contest.extend6 (h : Contest f b s j y)
    (L D : Finset V) (hl : L.card ≤ 6) (hd : D.card ≤ 6) :
    ∃ i, f.dest i ∈ group (A.edge b) (A.time c) (s+j*A.step) ∧
      f.dest i ∉ L ∧ y i ∉ D := by
  let G := group (A.edge b) (A.time c) (s+j*A.step)
  by_contra hn
  have hx := exchange f.opt (G \ L) D 0 (16*A.step+2*j*A.step) (by
    intro i hi
    obtain ⟨hh,hl'⟩ := mem_sdiff.mp hi
    have hy : y i ∈ D := Classical.byContradiction fun hy' => hn ⟨i,hh,hl',hy'⟩
    obtain ⟨ho,ht⟩ := h.alternate i hh
    right
    exact ⟨y i,hy,ho,by unfold priceAt;omega⟩)
  have lower : (G \ L).card * (16*A.step) ≤ ∑ x ∈ G \ L, f.cost x := by
    have hc : (G \ L).card * (16*A.step) = ∑ _x ∈ G \ L, 16*A.step := by simp [nsmul_eq_mul]
    rw [hc]
    refine sum_le_sum fun x hm => ?_
    obtain ⟨i,hi⟩ := used_has_row f.opt x (h.spent x (mem_sdiff.mp hm).1)
    have hp := f.opt.paid i
    rw [hi,priceAt] at hp
    omega
  have hw : j ≤ (G \ L).card + 6 :=
    h.many.trans ((card_le_card_sdiff_add_card (s:=G) (t:=L)).trans (Nat.add_le_add_left hl _))
  have h₁ := Nat.mul_le_mul_right (16*A.step) hw
  have h₂ := Nat.mul_le_mul_right (16*A.step+2*j*A.step) hd
  have h₃ := Nat.mul_le_mul_right A.step h.level
  have hp := A.step_pos
  nlinarith

open scoped Classical
def late (f : A.Assignment c) (y : A.Job c → V) (u : ℕ) (x : V) :=
  univ.filter fun v => u < A.time c v ∧ ∃ i, f.dest i = x ∧ y i = v

theorem Contest.deadline (h : Contest f b s j y) {x v : V}
    (hx : x ∈ group (A.edge b) (A.time c) (s+j*A.step))
    (hv : v ∈ late f y (s+j*A.step) x) :
    A.time c v ≤ s+j*A.step + 16*A.step*(late f y (s+j*A.step) x).card := by
  let u := s+j*A.step
  let D := late f y u x
  have hl := (mem_filter.mp hx).2
  have he := exchange f.opt {x} D (16*A.step+(u-A.time c x)) (16*A.step) (by
    intro i hi
    have hi' := mem_singleton.mp hi
    have hh : f.dest i ∈ group (A.edge b) (A.time c) (s+j*A.step) := hi'.symm ▸ hx
    have eq := (h.tail i hh).2.2.2.2.2.2
    rw [hi'] at eq
    by_cases ha : u < A.time c (y i)
    · right
      refine ⟨y i,mem_filter.mpr ⟨mem_univ _,ha,i,hi',rfl⟩,(h.alternate i hh).1,?_⟩
      unfold priceAt
      unfold u at ha
      omega
    left
    rw [priceAt,hi']
    unfold u at *
    omega)
  rw [sum_singleton,card_singleton,one_mul,Nat.mul_comm D.card] at he
  obtain ⟨hv',i,hi,rfl⟩ := (mem_filter.mp hv).2
  have hp := f.opt.paid i
  rw [priceAt,hi] at hp
  have eq := (h.tail i (hi.symm ▸ hx)).2.2.2.2.2.2
  change A.time c (y i) ≤ u + 16*A.step*D.card
  unfold u at *
  omega

end Barrier.Arena
