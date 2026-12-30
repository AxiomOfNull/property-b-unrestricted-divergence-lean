import Barrier.Contest
import Mathlib.Data.Fin.Tuple.Basic

namespace Barrier
open Finset
variable {V : Type} [DecidableEq V]

def Bundle (P : V → V → Prop) (n : ℕ) :=
  ∃ x y : Fin n → V, Function.Injective x ∧ Function.Injective y ∧ ∀ i, P (x i) (y i)

def Avoid (P : V → V → Prop) (n : ℕ) :=
  ∀ L D : Finset V, L.card ≤ n → D.card ≤ n → ∃ x y, x ∉ L ∧ y ∉ D ∧ P x y

theorem cons_inj {n : ℕ} {f : Fin n → V} {x : V} (hi : Function.Injective f)
    (hx : x ∉ univ.image f) : Function.Injective (Fin.cons x f : Fin (n+1) → V) := by
  intro i j h
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · simp only [Fin.cons_zero,Fin.cons_succ] at h
    exact (hx (mem_image.mpr ⟨_,mem_univ _,h.symm⟩)).elim
  · simp only [Fin.cons_zero,Fin.cons_succ] at h
    exact (hx (mem_image.mpr ⟨_,mem_univ _,h⟩)).elim
  simp only [Fin.cons_zero,Fin.cons_succ] at h
  exact congrArg Fin.succ (hi h)

theorem greedy {P : V → V → Prop} {n : ℕ} (h : Avoid P n) (k : ℕ) (hk : k ≤ n+1) :
    Bundle P k := by
  induction k with
  | zero => exact ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨x,y,hx,hy,hp⟩ := ih (by omega)
    have bd (f : Fin k → V) : (univ.image f).card ≤ n :=
      card_image_le.trans (by simp;omega)
    obtain ⟨a,b,ha,hb,hab⟩ := h _ _ (bd x) (bd y)
    refine ⟨Fin.cons a x,Fin.cons b y,cons_inj hx ha,cons_inj hy hb,fun i => ?_⟩
    cases i using Fin.cases with
    | zero => simpa using hab
    | succ i => simpa using hp i

theorem split_six {P Q : V → V → Prop} (h : Avoid (fun a b => P a b ∨ Q a b) 5) :
    Bundle P 4 ∨ Bundle Q 3 := by
  classical
  by_cases hp : Avoid P 3
  · exact Or.inl (greedy hp 4 le_rfl)
  unfold Avoid at hp
  push Not at hp
  obtain ⟨L,D,hl,hd,hp⟩ := hp
  have hq : Avoid Q 2 := by
    intro A B ha hb
    obtain ⟨x,y,hx,hy,hr⟩ := h (L ∪ A) (D ∪ B) ((card_union_le _ _).trans (by omega))
      ((card_union_le _ _).trans (by omega))
    simp only [mem_union,not_or] at hx hy
    exact ⟨x,y,hx.2,hy.2,hr.resolve_left (hp x y hx.1 hy.1)⟩
  exact Or.inr (greedy hq 3 le_rfl)

end Barrier
