import Barrier.UniformCut

noncomputable section
namespace Barrier.ShortCut
open Finset ErdosAsymptotic.Grid Real Plant
open scoped Classical
variable {V I C : Type} [DecidableEq V] [Fintype V] [Fintype C]

def mass (w : C → ℝ) (P : C → Prop) := ∑ i, w i * bit (P i)

theorem mass_le (w : C → ℝ) (P : C → Prop) (hw : ∀ i, 0 ≤ w i) :
    mass w P ≤ ∑ i, w i := sum_le_sum fun i _ =>
  mul_le_of_le_one_right (hw i) (by unfold bit;split <;> norm_num)

theorem many_pairs (D W : Finset V) {t : ℝ} (h : 2 ≤ t) (hh : t ≤ (D ∩ W).card) :
    t^2 / 2 ≤ ∑ v ∈ W, ∑ w ∈ W.erase v, bit (v ∈ D ∧ w ∈ D) := by
  let B := D ∩ W
  have ht : t ≤ B.card := hh
  have hb : 2 ≤ (B.card:ℝ) := h.trans ht
  calc
    _ ≤ (B.card:ℝ) * (B.card-1:ℝ) := by nlinarith
    _ = ∑ _v ∈ B, ((B.card:ℝ)-1) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ v ∈ B, ∑ w ∈ W.erase v, bit (v ∈ D ∧ w ∈ D) := by
      refine sum_le_sum fun v hv => ?_
      have hi : B.erase v ⊆ W.erase v := erase_subset_erase _ inter_subset_right
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => bit_nn _))
      have hx : ∀ w ∈ B.erase v, bit (v ∈ D ∧ w ∈ D) = 1 := fun w hw =>
        bit_pos ⟨(mem_inter.mp hv).1,(mem_inter.mp (mem_erase.mp hw).2).1⟩
      rw [sum_congr rfl hx,sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem hv,
        Nat.cast_sub (card_pos.mpr ⟨v,hv⟩),Nat.cast_one]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ =>
      sum_nonneg fun _ _ => bit_nn _

theorem mass_pairs (w : C → ℝ) (D : C → Finset V) (W : Finset V) (P : C → Prop)
    {t b : ℝ} (ht : 2 ≤ t) (hb : 0 ≤ b) (hw : ∀ i, 0 ≤ w i)
    (hp : ∀ i, P i → t ≤ (D i ∩ W).card)
    (pair : ∀ v u, v ≠ u → mass w (fun i => v ∈ D i ∧ u ∈ D i) ≤ b) :
    mass w P * (t^2/2) ≤ (W.card:ℝ)^2 * b := by
  unfold mass
  rw [sum_mul]
  calc
    _ ≤ ∑ i, w i * ∑ v ∈ W, ∑ u ∈ W.erase v, bit (v ∈ D i ∧ u ∈ D i) := by
      refine sum_le_sum fun i _ => ?_
      by_cases h : P i
      · rw [bit_pos h,mul_one]
        exact mul_le_mul_of_nonneg_left (many_pairs _ _ ht (hp i h)) (hw i)
      rw [bit_neg h,mul_zero,zero_mul]
      exact mul_nonneg (hw i) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => bit_nn _)
    _ ≤ ∑ _v ∈ W, ∑ _u ∈ W, b := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_le_sum fun v _ => ?_
      rw [sum_comm]
      refine (sum_le_sum fun u hu => pair v u (mem_erase.mp hu).1.symm).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => hb
    _ = _ := by rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,sq,mul_assoc]

end Barrier.ShortCut
