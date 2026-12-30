import Barrier.Usable

noncomputable section
namespace Barrier.Arena
open Finset ErdosAsymptotic.Exchange ErdosAsymptotic.Colour
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

open scoped Classical
variable {A : Arena V I} {c : Bool} {f : A.Assignment c} {b : I} {s j : ℕ}
    {y : A.Job c → V}

theorem Contest.ticket (h : Contest f b s j y) {i : A.Job c}
    (hi : f.dest i ∈ group (A.edge b) (A.time c) (s+j*A.step)) :
    A.Ticket c b s j (fun _ => True) (f.dest i) (y i) := by
  let u := s+j*A.step
  refine ⟨hi,(h.tail i hi).2.2.1,h.link _ hi trivial,fun hl =>
    ⟨late f y u (f.dest i),mem_filter.mpr ⟨mem_univ _,hl,i,rfl,rfl⟩,fun w hw => ?_⟩⟩
  obtain ⟨hh,r,hr,hr'⟩ := (mem_filter.mp hw).2
  refine ⟨hh,?_,(h.deadline hi hw).trans (Nat.add_le_add_left ?_ _)⟩
  · rw [← hr',← hr]
    exact h.link _ (hr.symm ▸ hi) trivial
  rw [Nat.mul_comm 16,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))

def FirstTest (A : Arena V I) (c : Bool) (b : I) (s j : ℕ) (x v : V) :=
  ((j = 100 ∨ (group (A.edge b) (A.time c) (s+(j-1)*A.step)).card < j-1) ∧
    A.time c x = s) ∨ A.time c v ≤ s-(j-1)*A.step

def Prescribed (A : Arena V I) (c : Bool) (b : I) (s j : ℕ) :=
  ∃ x v : Fin 3 → V, Function.Injective x ∧ Function.Injective v ∧
    (∀ i, A.Ticket c b s j (fun _ => True) (x i) (v i)) ∧ A.FirstTest c b s j (x 0) (v 0)

theorem Contest.prescribe (h : Contest f b s j y) (i : A.Job c)
    (hi : f.dest i ∈ group (A.edge b) (A.time c) (s+j*A.step))
    (ht : A.FirstTest c b s j (f.dest i) (y i)) : A.Prescribed c b s j := by
  obtain ⟨r,hr,m₁,n₁⟩ := h.extend6 {f.dest i} {y i} (by simp) (by simp)
  have bd (v w : V) : (insert v {w} : Finset V).card ≤ 6 :=
    (card_insert_le _ _).trans (by simp)
  obtain ⟨t,ht',m₂,n₂⟩ := h.extend6 _ _ (bd (f.dest i) (f.dest r)) (bd (y i) (y r))
  simp only [mem_insert,mem_singleton,not_or] at m₁ n₁ m₂ n₂
  have build (g : A.Job c → V) (hr : g r ≠ g i) (ht : g t ≠ g i ∧ g t ≠ g r) :
      Function.Injective (![g i,g r,g t] : Fin 3 → V) := by
    intro a b he
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; first | exact hr he | exact hr he.symm | exact ht.1 he | exact ht.1 he.symm | exact ht.2 he | exact ht.2 he.symm)
  refine ⟨_,_,build f.dest m₁ m₂,build y n₁ n₂,?_,ht⟩
  intro p
  fin_cases p
  · exact h.ticket hi
  · exact h.ticket hr
  exact h.ticket ht'

end Barrier.Arena
