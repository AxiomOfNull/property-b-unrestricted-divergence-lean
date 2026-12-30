import Barrier.ScreenBound
import Barrier.Crossed

noncomputable section
namespace Barrier.Sign
open Finset ErdosAsymptotic.Grid
variable {R C V : Type} [Fintype R] [Fintype C] [Fintype V] [DecidableEq V]
    (w : R → ℝ) (q : C → ℝ) (P : R → C → Prop)
    (E : R → Finset V) (F : C → Finset V)

def edge (p : R × C) := w p.1 * q p.2 * bit (P p.1 p.2)
def shared (i j : R) := ∑ c, q c * bit (P i c) * bit (P j c)
def inc (G : R → R → ℝ) := ∑ i, ∑ j, w i*w j * (shared q P i j * G i j)
def biases (c : ℝ) (p : R × C) := tilt c (E p.1) (F p.2)
def gain (i j : R) := (1.1:ℝ)^((E i ∩ E j).card)

theorem edge_sum (hw : ∀ i, 0 ≤ w i) (hq : ∀ x, 0 ≤ q x) :
    ∑ p, edge w q P p ≤ (∑ i, w i)*(∑ x, q x) := by
  rw [Fintype.sum_prod_type,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun x _ => mul_le_of_le_one_right (mul_nonneg (hw i) (hq x))
    (by unfold bit;split <;>norm_num)

theorem rectangle {G : R × C → R × C → ℝ} {B : R → R → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hq : ∀ x, 0 ≤ q x)
    (hn : ∀ i j, 0 ≤ G i j)
    (hb : ∀ i j x y, P i x → P j y → P i y → P j x → 1/16 * (B i j)^2 ≤ G (i,x) (j,y)) :
    inc w q P B ^ 2 ≤ ((∑ i, w i)^2) * (16*Screen.score G (edge w q P)) := by
  let W (z : R × R) := w z.1*w z.2
  let A (z : R × R) := shared q P z.1 z.2 * B z.1 z.2
  have cs : (∑ z, W z * A z)^2 ≤ (∑ z, W z)*∑ z, W z * A z ^ 2 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun z _ => mul_nonneg (hw _) (hw _))
      (fun z _ => mul_nonneg (mul_nonneg (hw _) (hw _)) (sq_nonneg _))
      (fun _ _ => le_of_eq (by ring))
  have he : inc w q P B = ∑ z, W z * A z := by rw [Fintype.sum_prod_type];rfl
  have hh : ∑ z, W z = (∑ i, w i)^2 := by
    rw [Fintype.sum_prod_type,sq,sum_mul]
    simp only [W,mul_sum]
  rw [he]
  refine cs.trans ?_
  rw [hh]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [Fintype.sum_prod_type,Screen.score,Fintype.sum_prod_type,mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [Fintype.sum_prod_type,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  change w i*w j * (shared q P i j * B i j)^2 ≤ _
  rw [mul_pow,shared,sq (∑ _ : C, _),sum_mul]
  simp only [mul_sum,sum_mul]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  have hp := hw i
  have hp' := hw j
  have hq₁ := hq x
  have hq₂ := hq y
  have hn' := hn (i,x) (j,y)
  by_cases ht : P i x ∧ P j y ∧ P i y ∧ P j x
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := ht
    have h := mul_le_mul_of_nonneg_left (hb i j x y h₁ h₂ h₃ h₄)
      (show 0 ≤ w i*w j*q x*q y by positivity)
    simp only [edge,bit_pos h₁,bit_pos h₂,bit_pos h₃,bit_pos h₄,mul_one]
    linarith only [h]
  have hz : q x * bit (P i x) * bit (P j x) * (q y * bit (P i y) * bit (P j y)) = 0 := by
    by_cases h₁ : P i x
    · by_cases h₂ : P j y
      · by_cases h₃ : P i y
        · simp [bit_neg (fun h₄ => ht ⟨h₁,h₂,h₃,h₄⟩)]
        simp [bit_neg h₃]
      simp [bit_neg h₂]
    simp [bit_neg h₁]
  rw [hz,zero_mul,mul_zero]
  exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hp hq₁) (bit_nn _))
    (mul_nonneg (mul_nonneg (mul_nonneg hp' hq₂) (bit_nn _)) hn'))

end Barrier.Sign
