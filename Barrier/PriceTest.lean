import Barrier.ListTheorem
noncomputable section
namespace Barrier.Product
open Finset Real Series ErdosAsymptotic.Grid
variable {V R Y C : Type} [Fintype V] [DecidableEq V] [Fintype Y] [Fintype C] [Fintype R]
  (π₀ : Law Y) (ν : Y → Law R) (E : R → Finset V) (μ : Law C) (F : C → Finset V)

def misses (y : Y) (s : Finset V) := 1 - rate (ν y) E s

theorem select (P : Y → C → Prop) {b m t : ℝ} (hb : 0 < b) (hm : 0 < m)
    (ht : 0 < t)
    (hy : ∀ y, b ≤ prob μ (P y))
    (hg : ∀ y c, P y c → m ≤ yieldCount (ν y) E (F c))
    (hz : π₀.avg (fun y => μ.avg (fun c => bit (P y c)*misses ν E y (F c))) ≤ b*t/2) :
    ∃ Q : Y → Finset V → Prop,
      b*m/2 ≤ onEvent π₀ (μ.image F) Q (fun y => yieldCount (ν y) E) ∧
      onEvent π₀ (μ.image F) Q (misses ν E) ≤ t := by
  let Q y s := m ≤ yieldCount (ν y) E s ∧ misses ν E y s ≤ t
  have h₀ (y s) : 0 ≤ misses ν E y s := sub_nonneg.mpr (unit_interval _ _ _).2
  have h (y c) : t*bit (P y c) ≤ t*bit (Q y (F c)) + bit (P y c)*misses ν E y (F c) := by
    by_cases hp : P y c
    · rw [bit_pos hp,mul_one,one_mul]
      by_cases hq : misses ν E y (F c) ≤ t
      · rw [bit_pos (show Q y (F c) from ⟨hg y c hp,hq⟩),mul_one]
        exact le_add_of_nonneg_right (h₀ _ _)
      exact le_add_of_nonneg_of_le (mul_nonneg ht.le (bit_nn _)) (le_of_not_ge hq)
    rw [bit_neg hp,mul_zero,zero_mul,add_zero]
    exact mul_nonneg ht.le (bit_nn _)
  have hv := π₀.mono fun y => μ.mono (h y)
  simp only [Law.mul _ t,Law.add] at hv
  have hu := (π₀.const b).symm.le.trans (π₀.mono hy)
  unfold prob at hu
  have hp : b/2 ≤ π₀.avg (fun y => μ.avg (fun c => bit (Q y (F c)))) := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [hz,hv,mul_le_mul_of_nonneg_left hu ht.le]
  refine ⟨Q,?_,?_⟩
  · rw [show b*m/2 = b/2*m by ring]
    refine (mul_le_mul_of_nonneg_right hp hm.le).trans ?_
    rw [← Law.mul',onEvent]
    refine π₀.mono fun y => ?_
    rw [← Law.mul',Law.image_avg]
    refine μ.mono fun c => ?_
    by_cases hh : Q y (F c)
    · exact mul_le_mul_of_nonneg_left hh.1 (bit_nn _)
    simp only [bit_neg hh,zero_mul,le_refl]
  refine le_trans (b:=π₀.avg (fun _ => t)) (π₀.mono fun y => ?_) (π₀.const t).le
  refine le_trans (b:=(μ.image F).avg (fun _ => t)) (Law.mono _ fun s => ?_) (Law.const _ _).le
  by_cases hh : Q y s
  · rw [bit_pos hh,one_mul]; exact hh.2
  rw [bit_neg hh,zero_mul]; exact ht.le

end Barrier.Product
