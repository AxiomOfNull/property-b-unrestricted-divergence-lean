import Barrier.IncidenceEnergy
noncomputable section
namespace Barrier.Sign
open Finset ErdosAsymptotic.Grid
variable {R C V X : Type} [Fintype R] [Fintype C] [Fintype V] [DecidableEq V] [Fintype X]
    (w : R → ℝ) (q : C → ℝ) (P : R → C → Prop)
    (E : R → Finset V) (F : C → Finset V)

theorem twelve {c K ε : ℝ} (hc : c^2 ≤ 1) (hb : (1.1:ℝ)^2 ≤ 1+c^2/4)
    (hw : ∀ i, 0 ≤ w i) (hq : ∀ x, 0 ≤ q x)
    (hp : ∀ i x, P i x → (E i ∩ F x).card ≤ 1)
    (s : Screen (R × C) X (kernel (biases E F c) univ))
    (A : X → Prop) (hK : 0 ≤ K) (he : 0 < ε)
    (hm : ∀ x, A x → s.mass (edge w q P) x ≤ K)
    (hg : ∀ i x, P i x → ε ≤ (s.p (i,x)).avg (fun z => bit (A z))) :
    inc w q P (gain E) ^ 2 ≤
      (∑ i, w i)^2 * (16*(K*((∑ i, w i)*(∑ x, q x))/ε^2)) := by
  have hnn (p) : 0 ≤ edge w q P p := mul_nonneg (mul_nonneg (hw _) (hq _)) (bit_nn _)
  have hs := s.bound (edge w q P) A hK he hnn hm (by
    rintro ⟨i,x⟩ h
    exact hg i x (by by_contra hh; simp [edge,bit,hh] at h))
  have hr (p p') : 0 ≤ kernel (biases E F c) univ p p' :=
    prod_nonneg fun _ _ => le_trans (by norm_num : (0:ℝ) ≤ 3/4) (tilt_nn hc _ _ _ _ _)
  refine (rectangle w q P hw hq hr (fun i j x y h₁ h₂ h₃ h₄ =>
    crossed hc hb (E i) (F x) (E j) (F y) (hp i x h₁) (hp i y h₃) (hp j x h₄) (hp j y h₂))).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hs.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (edge_sum w q P hw hq) hK) (sq_nonneg _))) (by norm_num)) (sq_nonneg _)

theorem inc_identity :
    inc w q P (gain E) =
      ∑ c, q c * ∑ i, w i * bit (P i c) * ∑ j, w j * bit (P j c) * gain E i j := by
  unfold inc shared
  simp only [sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun c _ => by ring

end Barrier.Sign
