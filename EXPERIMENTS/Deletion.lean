import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Single-coordinate deletion under a product law on a finite dictionary.
The function f can depend on the entire sampled subset. -/

namespace ContactEstimates
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

def mass (p : α → ℝ) (s : Finset α) : ℝ :=
  ∏ i, if i ∈ s then p i else 1 - p i

theorem insert_ratio (p : α → ℝ) (s : Finset α) (x : α) (hx : x ∉ s) :
    (1 - p x) * mass p (insert x s) = p x * mass p s := by
  unfold mass
  rw [← mul_prod_erase _ _ (mem_univ x), ← mul_prod_erase univ
    (fun i => if i ∈ s then p i else 1 - p i) (mem_univ x)]
  have he : (∏ i ∈ univ.erase x, if i ∈ insert x s then p i else 1 - p i) =
      ∏ i ∈ univ.erase x, if i ∈ s then p i else 1 - p i := by
    refine prod_congr rfl ?_
    intro i hi
    simp [(mem_erase.mp hi).1]
  rw [he, ite_eq_left (mem_insert_self x s), ite_eq_right hx]
  ring

theorem delete_singleton (p : α → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1/2)
    (E : Finset α) (x : α) (hx : x ∈ E)
    (f g : Finset α → ℝ) (hf : ∀ s, 0 ≤ f s)
    (hfg : ∀ s, Disjoint s E → f (insert x s) ≤ g s) :
    (∑ s ∈ univ.filter (fun s : Finset α => s ∩ E = {x}), mass p s * f s) ≤
      2 * p x * ∑ s ∈ univ.filter (fun s : Finset α => Disjoint s E), mass p s * g s := by
  have hdel (s : Finset α) (hs : s ∩ E = {x}) : Disjoint (s.erase x) E := by
    refine disjoint_left.mpr ?_
    intro i hi hiE
    have ht : i ∈ s ∩ E := mem_inter.mpr ⟨(mem_erase.mp hi).2, hiE⟩
    rw [hs] at ht
    exact (mem_erase.mp hi).1 (mem_singleton.mp ht)
  have hins (s : Finset α) (hs : Disjoint s E) : insert x s ∩ E = {x} := by
    ext i
    simp only [mem_inter, mem_insert, mem_singleton]
    exact ⟨fun h => h.1.resolve_right (fun hi => disjoint_left.mp hs hi h.2),
      fun h => ⟨Or.inl h, h.symm ▸ hx⟩⟩
  have hx0 (s : Finset α) (hs : Disjoint s E) : x ∉ s :=
    fun h => disjoint_left.mp hs h hx
  have hmass (s : Finset α) : 0 ≤ mass p s := by
    apply prod_nonneg
    intro i _
    split
    · exact (hp i).1
    · linarith [(hp i).2]
  let T := univ.filter (fun s : Finset α => Disjoint s E)
  calc
    _ = ∑ s ∈ T, mass p (insert x s) * f (insert x s) := by
      refine sum_bij' (fun s _ => s.erase x) (fun s _ => insert x s) ?_ ?_ ?_ ?_ ?_
      · intro s hs
        exact mem_filter.mpr ⟨mem_univ _, hdel s (mem_filter.mp hs).2⟩
      · intro s hs
        exact mem_filter.mpr ⟨mem_univ _, hins s (mem_filter.mp hs).2⟩
      · intro s hs
        have ht : x ∈ s ∩ E := by rw [(mem_filter.mp hs).2]; exact mem_singleton_self x
        exact insert_erase (mem_inter.mp ht).1
      · intro s hs
        exact erase_insert (hx0 s (mem_filter.mp hs).2)
      · intro s hs
        have ht : x ∈ s ∩ E := by rw [(mem_filter.mp hs).2]; exact mem_singleton_self x
        rw [insert_erase (mem_inter.mp ht).1]
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum ?_
      intro s hs
      have hd := (mem_filter.mp hs).2
      have h1 := insert_ratio p s x (hx0 s hd)
      have h2 : mass p (insert x s) ≤ 2 * p x * mass p s := by
        nlinarith [(hp x).2, hmass (insert x s)]
      rw [← mul_assoc]
      exact mul_le_mul h2 (hfg s hd) (hf _) (le_trans (hmass _) h2)

#print axioms insert_ratio
#print axioms delete_singleton
end ContactEstimates
