import Barrier.PackGrid

noncomputable section
namespace Barrier.ShortCut
open Finset ErdosAsymptotic.Grid Real Plant
open scoped Classical
variable {V I C : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Rows Factory Restrict

def idx (m : ℕ) (c : Bool) (i : ℕ) := if c then m+i else m-i

theorem sub_total (P : ℕ → ℝ) (hp : ∀ t, 0 ≤ P t) {L N m : ℕ}
    (h₁ : N < m) (h₂ : m+N ≤ L) (c : Bool) :
    ∑ i ∈ range N, P (idx m c i - 1) ≤ ∑ t ∈ range L, P t := by
  let f i := idx m c i - 1
  have hi : Set.InjOn f (range N : Set ℕ) := by
    intro x hx y hy he
    have hx' := mem_range.mp hx
    have hy' := mem_range.mp hy
    unfold f idx at he
    cases c <;> simp only [Bool.false_eq_true,ite_true,ite_false] at he <;> omega
  rw [← sum_image (f:=P) hi]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ => hp t)
  intro t ht
  obtain ⟨i,hi',rfl⟩ := mem_image.mp ht
  have hx := mem_range.mp hi'
  apply mem_range.mpr
  unfold f idx;split <;> omega

theorem choose_index (P : Bool → ℕ → ℝ) (hp : ∀ c t, 0 ≤ P c t) {L N m : ℕ}
    (h₁ : N < m) (h₂ : m+N ≤ L) (hN : 0 < N) {z H : ℝ} (hz : 0 < z)
    (h : ∀ c, ∑ t ∈ range L, z * P c t ≤ H)
    (hH : 2*H ≤ (N:ℝ)*(z*(1/4))) :
    ∃ i < N, P true (idx m true i - 1) + P false (idx m false i - 1) ≤ 1/4 := by
  have hu (c) := (sub_total (fun t => z*P c t)
    (fun t => mul_nonneg hz.le (hp c t)) h₁ h₂ c).trans (h c)
  by_contra! hn
  apply (not_lt_of_ge ((add_le_add (hu true) (hu false)).trans
    ((two_mul H).symm.le.trans hH)))
  rw [← sum_add_distrib,show (N:ℝ)*(z*(1/4)) = ∑ _ ∈ range N, z*(1/4) by simp]
  refine sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hN.ne') fun i hi => ?_
  rw [← mul_add]
  exact mul_lt_mul_of_pos_left (hn i (mem_range.mp hi)) hz

end Barrier.ShortCut
