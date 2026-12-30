import Barrier.Endpoint

noncomputable section
namespace Barrier.Sign
open Finset ErdosAsymptotic.Grid Real
open scoped Classical
variable {V I X : Type} [Fintype V] [DecidableEq V] [Fintype X]

def likelihood (b : V → ℝ) (z : V → Bool) := ∏ v, (1+b v*sign (z v))

theorem local_shift {b d h x y p : ℝ} {z : Bool} (hb : |b| ≤ 49/50)
    (hd : b = 0 ∨ d = h) (hy : 0 ≤ y)
    (hp : 2*p ≤ 1+b*sign z+x*d+y) :
    p ≤ 1/2 * (1+b*sign z) * exp (x*d+50*y+x*drift b h z) := by
  have ht : |b*sign z| ≤ 49/50 := by cases z <;> simpa [sign] using hb
  have h₀ : 1/50 ≤ 1+b*sign z := by linarith [(abs_le.mp ht).1]
  have h₁ : 0 < 1+b*sign z := by linarith
  have h₂ : (1+b*sign z)*(d+drift b h z) = d := by
    rcases hd with hh|hh
    · simp [drift,hh]
    unfold drift;rw [hh,mul_add,mul_div_cancel₀ _ h₁.ne'];ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity))
  linarith only [hp,congrArg (x * ·) h₂,mul_le_mul_of_nonneg_right h₀ hy]

theorem shift_bound (Z : Finset V) (b h d y p : V → ℝ) (z : V → Bool) {x δ : ℝ}
    (hx : |x| ≤ δ) (hb : ∀ v, |b v| ≤ 49/50) (hout : ∀ v ∉ Z, b v = 0)
    (hd : ∀ v ∈ Z, b v = 0 ∨ d v = h v) (hy : ∀ v ∈ Z, 0 ≤ y v)
    (hp : ∀ v ∈ Z, 0 ≤ p v ∧ 2*p v ≤ 1+b v*sign (z v)+x*d v+y v) :
    ∏ v ∈ Z, p v ≤ (1/2:ℝ)^Z.card * exp (x*(∑ v ∈ Z, d v)+50*∑ v ∈ Z, y v) *
      (likelihood b z * factor b h δ z) := by
  have hl : likelihood b z = ∏ v ∈ Z, (1+b v*sign (z v)) := by
    exact (prod_subset (subset_univ Z) (fun v _ hv => by simp [hout v hv])).symm
  have hs : shift b h z = ∑ v ∈ Z, drift (b v) (h v) (z v) := by
    exact (sum_subset (subset_univ Z) (fun v _ hv => by simp [hout v hv,drift])).symm
  have hn : 0 ≤ likelihood b z := by
    refine prod_nonneg fun v _ => ?_
    have hh := abs_le.mp (hb v)
    cases z v <;> simp [sign] <;> linarith
  have he : exp (x*shift b h z) ≤ factor b h δ z := by
    apply exp_le_exp.mpr
    exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul_of_nonneg_right hx (abs_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hn)
    (by positivity))
  refine (prod_le_prod₀ (fun v hv => (hp v hv).1) (fun v hv =>
    local_shift (hb v) (hd v hv) (hy v hv) (hp v hv).2)).trans_eq ?_
  rw [hl,hs,prod_mul_distrib,prod_mul_distrib,prod_const,← exp_sum,sum_add_distrib,
    sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,exp_add]
  ring

end Barrier.Sign
