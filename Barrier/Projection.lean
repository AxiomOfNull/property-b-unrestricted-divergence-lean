import Barrier.Cutoff

noncomputable section
namespace Barrier
open Finset ErdosAsymptotic.Grid

variable {A V X : Type*} [Fintype A] [Fintype V] [Fintype X]
    (μ : Law X) (p : Channel X A) (q : Channel X V)

def prob (ν : Law A) (P : A → Prop) := ν.avg fun x => bit (P x)
def squared (μ : Law X) (p : Channel X A) (D : A → Prop) :=
  p.base.avg (fun t => bit (D t) * p.density μ t ^ 2)
def tail (μ : Law X) (p : Channel X A) (D : A → Prop) (L : ℝ) :=
  squared μ p (fun t => D t ∧ L < p.density μ t)

def paired (D : A → Prop) (z : X × X) :=
  p.base.avg fun t => bit (D t) * (p.g z.1 t * p.g z.2 t)

theorem weighted_energy (D : A → Prop) :
    squared μ p D = (μ.pair μ).avg (paired p D) := by
  rw [Law.pair_avg]
  unfold paired squared
  simp_rw [Law.commute μ p.base (fun y t => bit (D t) * (p.g _ t * p.g y t)),
    Law.mul]
  rw [Law.commute μ p.base (fun x t => bit (D t) * (p.g x t * μ.avg (fun y => p.g y t)))]
  simp only [Law.mul,Law.mul',Channel.density,sq]

omit [Fintype X] in
theorem paired_tensor (D : A → Prop) (z : X × X) :
    paired (p.tensor q) (fun t => D t.1) z = paired p D z * q.energy z := by
  simp only [paired,Channel.tensor,Channel.energy,Law.pair_avg]
  simp_rw [mul_mul_mul_comm (p.g z.1 _) (q.g z.1 _) (p.g z.2 _) (q.g z.2 _),
    Law.mul,← mul_assoc,Law.mul']

/-- Loss of deleting every extension of an exceptional shorter tuple. -/
theorem extension_loss (D : A → Prop) :
    squared μ (p.tensor q) (fun t => D t.1) ^ 2 ≤ squared μ p D *
      (μ.pair μ).avg (fun z => p.energy z * q.energy z ^ 2) := by
  rw [weighted_energy,weighted_energy]
  have hp (z) : 0 ≤ paired p D z :=
    Law.nonneg _ fun _ => mul_nonneg (bit_nn _) (mul_nonneg (p.nn _ _) (p.nn _ _))
  refine Law.cs _ _ _ _ hp (fun z => mul_nonneg (p.en_nn _) (sq_nonneg _)) ?_
  intro z
  rw [paired_tensor,mul_pow,sq (paired p D z),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hp _)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact p.base.mono fun t => mul_le_of_le_one_left (mul_nonneg (p.nn _ _) (p.nn _ _))
    (by unfold bit; split <;> norm_num)

def slice (t : A) :=
  q.base.avg (fun v => (p.tensor q).density μ (t,v) ^ 2)

theorem slice_total :
    p.base.avg (slice μ p q) = (μ.pair μ).avg (fun z => p.energy z * q.energy z) := by
  have h := (p.tensor q).density_sq μ
  rw [show (p.tensor q).base = p.base.pair q.base from rfl,Law.pair_avg] at h
  unfold slice
  simpa only [show (p.tensor q).energy = _ from funext (p.tensor_energy q)] using h

def dropSet (D : A → Prop) (R : ℝ) (t : A) := D t ∧ R < slice μ p q t

theorem drop_loss (D : A → Prop) {R L U : ℝ} (hR : 0 < R)
    (h₁ : (μ.pair μ).avg (fun z => p.energy z * q.energy z) ≤ U) :
    squared μ p (dropSet μ p q D R) ≤ tail μ p D L + L^2 * (U/R) := by
  have hprob : prob p.base (dropSet μ p q D R) ≤ U/R := by
    rw [le_div_iff₀ hR,mul_comm,prob,← Law.mul]
    refine le_trans (p.base.mono ?_) ((slice_total μ p q).trans_le h₁)
    intro t
    by_cases h : dropSet μ p q D R t
    · rw [bit_pos h,mul_one]; exact h.2.le
    · rw [bit_neg h,mul_zero]; exact q.base.nonneg fun _ => sq_nonneg _
  refine le_trans ?_ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hprob (sq_nonneg L)))
  unfold tail prob squared
  rw [← Law.mul,← Law.add]
  refine p.base.mono fun t => ?_
  by_cases h : dropSet μ p q D R t
  · rw [bit_pos h,mul_one,one_mul]
    by_cases hh : L < p.density μ t
    · rw [bit_pos (And.intro h.1 hh),one_mul]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · exact (pow_le_pow_left₀ (p.density_nn μ t) (le_of_not_gt hh) 2).trans
        (le_add_of_nonneg_left (mul_nonneg (bit_nn _) (sq_nonneg _)))
  · rw [bit_neg h,zero_mul,mul_zero,add_zero]
    exact mul_nonneg (bit_nn _) (sq_nonneg _)

end Barrier
