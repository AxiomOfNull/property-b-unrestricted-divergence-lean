module
public import Asymptotic.Triple

@[expose] public section
noncomputable section
namespace ErdosAsymptotic.Grid
open Finset Prefix Distance

variable {α ι : Type*} [DecidableEq α]

/-- Integrate the sparse fee on a shifted grid. The weight bound only applies
after paying the probability that the specified trace is present. -/
theorem gap_sum (I : Finset ι) (U : ι → Finset α) (V : Finset α)
    (hU : ∀ a ∈ I, U a ⊆ V) {k H B : ℝ} (hk : 0 < k) (hh : 0 ≤ H) (hb : 0 ≤ B)
    (p r g : ℕ → ℝ) (n d : ℕ) (hp : ∀ i < n+d, 0 ≤ p i ∧ p i ≤ 1)
    (hr : ∀ i < n, 0 ≤ r i ∧ r i ≤ 1) (he : ∀ i < n, p (d+i) * r i = p i)
    (hg : ∀ i < n, ∀ a ∈ I, g i * (p (d+i))^(U a).card ≤ B) :
    (∑ i ∈ range n, g i * avg (p (d+i)) V (gap I U k H (r i))) ≤
      I.card * B * (d * (Real.log (k+H) - Real.log k)) := by
  let F (S : Finset α) := cap k H (count I U S)
  let f (a : ι) (i : ℕ) := avg (p i) (V \ U a) (fun S => F (S ∪ U a))
  have hdiff (a : ι) (i : ℕ) (hi : i < n) : 0 ≤ f a (d+i) - f a i := by
    obtain ⟨hp₀,hp₁⟩ := hp (d+i) (by omega)
    obtain ⟨hr₀,hr₁⟩ := hr i hi
    unfold f
    rw [← he i hi, ← thin, sub_nonneg]
    refine avg_mono hp₀ hp₁ fun S _ => ?_
    refine le_trans ?_ (avg_const (r i) S (F (S ∪ U a))).le
    refine avg_mono hr₀ hr₁ fun R hR => ?_
    have hs : R ∪ U a ⊆ S ∪ U a := union_subset_union hR (Subset.refl _)
    exact sub_le_sub (Real.log_le_log
      (add_pos_of_pos_of_nonneg hk (le_min hh (count_nn _ _ _)))
      (add_le_add le_rfl (min_le_min le_rfl (count_mono I U hs)))) le_rfl
  let W (i : ℕ) (a : ι) (S : Finset α) :=
    if U a ⊆ S then avg (r i) (S \ U a) (fun R => F S - F (R ∪ U a)) else 0
  have hsplit (i : ℕ) : avg (p (d+i)) V (gap I U k H (r i)) =
      ∑ a ∈ I, avg (p (d+i)) V (W i a) := by
    rw [← avg_sum]
    congr 1
    funext S
    rw [gap, sum_filter]
  simp_rw [hsplit, mul_sum]
  rw [sum_comm, mul_assoc, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun a ha => ?_
  have bound : (∑ i ∈ range n, (f a (d+i) - f a i)) ≤
      d * (Real.log (k+H) - Real.log k) :=
    integrated_gap hk hh I U V (U a) p n d hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bound hb)
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hin := mem_range.mp hi
  unfold W
  rw [gap_transfer _ _ V (U a) (hU a ha) F, he i hin, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hg i hin a ha) (hdiff a i hin)

end ErdosAsymptotic.Grid
