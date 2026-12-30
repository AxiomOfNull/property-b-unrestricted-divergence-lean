import Barrier.Survival
import Barrier.LemmaM

noncomputable section
namespace Barrier.Array
open Finset ErdosAsymptotic.Grid
variable {V X : Type} [Fintype V] [Fintype X] [DecidableEq V]
    (μ : Law X) (E : X → Finset V) (q : Channel X V) (P : V → ℕ)

omit [Fintype X] [DecidableEq V] in
theorem tiny_cells {ρ : ℝ} (hr : 0 < ρ) {B : ℕ} (hP : ∀ v, P v < B)
    (T : Finset V) (hT : ∀ v ∈ T, q.space.mass P (P v) < ρ) :
    ∑ v ∈ T, q.base.p v ≤ B*ρ := by
  have he (v) (hv : v ∈ T) : q.base.p v =
      ∑ i ∈ range B, if P v = i ∧ q.space.mass P i < ρ then q.base.p v else 0 := by
    rw [sum_eq_single_of_mem (P v) (mem_range.mpr (hP v))]
    · simp [hT v hv]
    · intro i _ hi; simp [Ne.symm hi]
  rw [sum_congr rfl he,sum_comm]
  refine (sum_le_card_nsmul _ _ ρ ?_).trans_eq (by simp)
  intro i _
  by_cases h : q.space.mass P i < ρ
  · simp only [h,and_true]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => by
      split; exact q.base.nn _; exact le_rfl)).trans h.le
  · simpa [h] using hr.le

theorem retained_rare {n D δ A ρ : ℝ} (hn : 0 < n) (hd : 0 < δ) (hD : 0 < D)
    (hr : 0 < ρ) {B : ℕ} (hP : ∀ v, P v < B)
    (hs : ∀ x, ((E x).card:ℝ) ≤ n)
    (hp : ∀ v ∈ high μ E n δ, q.base.p v = 1/(D*n^2))
    (ha : ∀ v, marginal μ E v ≤ A/n)
    (T : Finset V) (hT : ∀ v, v ∈ T ↔ q.retain P (fun w => w ∈ high μ E n δ) ρ v) :
    prob (μ.pair μ) (rare E T) ≤ δ + D*A^2*(B*ρ) := by
  let H := high μ E n δ
  let L := H \ T
  have he (z) : bit (rare E T z) ≤ bit (rare E H z) +
      ∑ v ∈ L, member E v z.1 * member E v z.2 := by
    have h₀ (v) (_ : v ∈ L) : 0 ≤ member E v z.1 * member E v z.2 := mul_nonneg (bit_nn _) (bit_nn _)
    by_cases h : rare E T z
    · rw [bit_pos h]
      obtain ⟨v,hv,h₁,h₂⟩ := h
      by_cases hh : v ∈ H
      · refine le_add_of_nonneg_of_le (bit_nn _) (le_trans ?_
          (single_le_sum h₀ (mem_sdiff.mpr ⟨hh,hv⟩)))
        simp only [member,bit_pos h₁,bit_pos h₂,one_mul,le_refl]
      · rw [bit_pos (show rare E H z from ⟨v,hh,h₁,h₂⟩)]
        exact le_add_of_nonneg_right (sum_nonneg h₀)
    · rw [bit_neg h]; exact add_nonneg (bit_nn _) (sum_nonneg h₀)
  have ht (v) (hv : v ∈ L) : q.space.mass P (P v) < ρ :=
    lt_of_not_ge fun hh => (mem_sdiff.mp hv).2 ((hT v).mpr ⟨(mem_sdiff.mp hv).1,hh⟩)
  refine (Law.mono (μ.pair μ) he).trans ?_
  rw [Law.add,Law.sum (μ.pair μ) L (fun z v => member E v z.1 * member E v z.2)]
  refine add_le_add (rare_prob μ E hn hd hs) (le_trans ?_
    (mul_le_mul_of_nonneg_left (tiny_cells q P hr hP L ht) (by positivity)))
  rw [mul_sum]
  refine sum_le_sum fun v hv => ?_
  simp only [Law.pair_avg,Law.mul,Law.mul',hp v (mem_sdiff.mp hv).1]
  have hc : 0 ≤ marginal μ E v := μ.nonneg fun _ => bit_nn _
  refine (mul_self_le_mul_self hc (ha v)).trans_eq ?_
  field_simp

theorem discard_bound {n δ : ℝ} (J : Finset V) (L : ℝ)
    (h : prob (μ.pair μ) (rare E J) ≤ δ) (s : ℕ) {e : ℝ} (he : 0 ≤ e)
    (hm : δ * (μ.pair μ).avg (fun z => common E z ^ (s*2)) ≤ e^2) :
    tailSq μ E (fun _ => True) n s L ≤ tailSq μ E (fun v => v ∈ J) n s L + e := by
  refine (discard μ E _ n L s).trans (add_le_add le_rfl (le_of_sq_le_sq ?_ he))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right h
    (Law.nonneg _ (f := fun z => common E z ^ (s*2)) (fun z => by unfold common; positivity))).trans hm)
  apply Law.cs
  · exact fun _ => bit_nn _
  · intro z; unfold common; positivity
  intro z
  rw [mul_pow,pow_mul]
  unfold bit
  split <;> simp

end Barrier.Array
