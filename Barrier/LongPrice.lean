import Barrier.WitnessMass

noncomputable section
namespace Barrier.Product
open Finset Real ErdosAsymptotic.Grid Series
variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X]
    (σ : Law (Finset V)) (π₀ : Law X)

def cost2 (W : V × V → ℝ) (s : Finset V) := ∑ z, W z * pairBit s z

omit [DecidableEq V] in
theorem cost2_nn (W : V × V → ℝ) (hw : ∀ z, 0 ≤ W z) (s : Finset V) : 0 ≤ cost2 W s :=
  sum_nonneg fun _ _ => mul_nonneg (hw _) (mul_nonneg (bit_nn _) (bit_nn _))

theorem pair_energy {a K : ℝ} (ha : 0 < a) (h : SelfBound σ id a K) :
    (∑ z : V × V, (σ.avg fun s => pairBit s z)^2) ≤ Matrix.momentCap (a/3) K 2 := by
  have he (z : V × V) : (σ.avg fun s => pairBit s z)^2 =
      (σ.pair σ).avg (fun t => bit (z.1 ∈ t.1 ∩ t.2) * bit (z.2 ∈ t.1 ∩ t.2)) := by
    simp only [mem_inter,Array.bit_and,Law.pair_avg,sq,pairBit]
    simp_rw [mul_mul_mul_comm (bit (z.1 ∈ _)) (bit (z.1 ∈ _)) (bit (z.2 ∈ _)) (bit (z.2 ∈ _)),
      Law.mul,Law.mul']
  simp_rw [he]
  rw [← Law.sum (σ.pair σ) univ (fun t (z : V × V) => bit (z.1 ∈ t.1 ∩ t.2) * bit (z.2 ∈ t.1 ∩ t.2))]
  refine Eq.trans_le ?_ (Array.ordinary_moment (σ.pair σ) (Array.common id)
    (fun _ => by unfold Array.common; positivity) 2 ha h)
  congr 1
  funext t
  simp only [Fintype.sum_prod_type,← mul_sum,Array.sum_member,← sum_mul,Array.common,id,sq]

theorem cost2_bound {a K : ℝ} (ha : 0 < a) (h : SelfBound σ id a K) (W : X → V × V → ℝ)
    (hw : ∀ x z, 0 ≤ W x z) {B A : ℝ} (hb : 0 ≤ B)
    (h₁ : ∀ z, π₀.avg (fun x => W x z) ≤ B)
    (h₂ : ∀ x, ∑ z, W x z ≤ A) :
    (π₀.avg (fun x => σ.avg (cost2 (W x))))^2 ≤ B*A * Matrix.momentCap (a/3) K 2 := by
  let G z := π₀.avg (fun x => W x z)
  have hg : (∑ z, G z^2) ≤ B*A := by
    refine (sum_le_sum (g := fun z => B * G z) ?_).trans ?_
    · intro z _
      rw [sq]
      exact mul_le_mul_of_nonneg_right (h₁ _) (π₀.nonneg fun _ => hw _ _)
    · rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hb
      unfold G
      rw [← Law.sum π₀ univ W]
      exact (π₀.mono h₂).trans_eq (π₀.const _)
  unfold cost2
  simp only [Law.sum,Law.mul,Law.mul']
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul hg (pair_energy σ ha h)
    (sum_nonneg fun _ _ => sq_nonneg _) ((sum_nonneg fun _ _ => sq_nonneg _).trans hg))

theorem charge (ν : Law X) (E : X → Finset V) (s e : Finset V) (L : ℝ) :
    yieldCount ν E s ≤ ((s ∩ e).card:ℝ) +
      (∑ v ∈ frequent ν E e L, bit (v ∈ s)) +
      bit (Disjoint s e) * (s.card:ℝ) + cost2 (boxCount ν E e L) s := by
  have h := sum_le_sum (s := univ) fun v _ => box_charge ν E s e L v
  simp only [sum_add_distrib,Array.sum_member,missed,← mul_sum] at h
  rw [cost2,Fintype.sum_prod_type,sum_comm (s := univ) (t := univ)]
  have he : (∑ v, bit (v ∈ frequent ν E e L) * bit (v ∈ s)) =
      ∑ v ∈ frequent ν E e L, bit (v ∈ s) := by
    have hx (v) : bit (v ∈ frequent ν E e L) * bit (v ∈ s) =
        if v ∈ frequent ν E e L then bit (v ∈ s) else 0 := by
      split
      · rw [bit_pos ‹_›,one_mul]
      · rw [bit_neg ‹_›,zero_mul]
    simp_rw [hx]; rw [← sum_filter]; simp
  rw [he] at h
  exact h

end Barrier.Product
