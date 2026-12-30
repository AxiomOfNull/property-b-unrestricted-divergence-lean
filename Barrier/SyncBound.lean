import Barrier.Record
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A replacement for the information argument. -/
noncomputable section
namespace Barrier.Law
open Finset Real
variable {X T : Type*} [Fintype X] [Fintype T]

theorem exp_avg (μ : Law X) (f : X → ℝ) : exp (μ.avg f) ≤ μ.avg (fun x => exp (f x)) := by
  have h := μ.mono (fun x => Real.add_one_le_exp (f x - μ.avg f))
  rw [add,sub,const,const,sub_self,zero_add] at h
  simp only [Real.exp_sub,div_eq_mul_inv] at h
  rw [mul'] at h
  exact (one_le_div (exp_pos _)).mp (by simpa only [div_eq_mul_inv] using h)

theorem poly_exp (k : ℕ) {a z : ℝ} (ha : 0 < a) (hz : 0 ≤ z) :
    (1+z)^k * exp (a*z)^2 ≤
      (((k:ℝ)+1)/a)^k * exp a * exp (3*a*z) := by
  let r := ((k:ℝ)+1)/a
  have hr : 0 < r := by unfold r; positivity
  have h₁ : 1+z ≤ r * exp ((1+z)/r) := by
    rw [mul_comm,← div_le_iff₀ hr]
    linarith only [Real.add_one_le_exp ((1+z)/r)]
  have h₂ : (k:ℝ)*((1+z)/r) ≤ a*(1+z) := by
    unfold r
    field_simp
    nlinarith
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ k)
    (sq_nonneg _)).trans ?_
  rw [mul_pow,← exp_natCast_mul,← exp_natCast_mul,mul_assoc,mul_assoc,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr.le _)
  rw [exp_le_exp]
  push_cast
  linarith

def syncLimit (a K D : ℝ) (k : ℕ) :=
  ((k:ℝ) * log (D * ((k:ℝ)+1) / a) + a + log K) / (2*a)

/-- The order k log k synchronization bound, for every finite k.
S is the intersection size under independent or synchronized sampling. -/
theorem sync_limit (μ : Law X) (q : X → Law T) (S : X × X → ℝ)
    (k : ℕ) (b : T → ℝ) (hb : ∀ t, 0 < b t)
    {a K D : ℝ} (ha : 0 < a) (hK : 0 < K) (hD : 0 < D)
    (hS : ∀ z, 0 ≤ S z)
    (hm : (μ.pair μ).avg (fun z => exp (3*a*S z)) ≤ K)
    (hs : (∑ t, b t) ≤ D^k)
    (ho : ∀ x y, overlap (q x) (q y) b ≤ (1+S (x,y))^k) :
    (μ.sync q).avg (fun z => S z.2) ≤ syncLimit a K D k := by
  have h := μ.synchronize q (fun z => exp (a*S z)) b hb
  have h₀ := exp_avg (μ.sync q) (fun z => a*S z.2)
  rw [mul] at h₀
  have h₁ := (pow_le_pow_left₀ (exp_pos _).le h₀ 2).trans h
  have h₂ : exp (a * (μ.sync q).avg (fun z => S z.2)) ^ 2 ≤
      D^k * ((((k:ℝ)+1)/a)^k * exp a * K) := by
    refine h₁.trans (mul_le_mul hs ?_ (nonneg _ fun z => ?_) (by positivity))
    · refine le_trans (mono _ fun z => (mul_le_mul_of_nonneg_right (ho z.1 z.2)
        (sq_nonneg _)).trans (poly_exp k ha (hS z))) ?_
      rw [mul]
      exact mul_le_mul_of_nonneg_left hm (by positivity)
    · exact mul_nonneg (sum_nonneg fun t _ => div_nonneg
        (mul_nonneg ((q _).nn _) ((q _).nn _)) (hb t).le) (sq_nonneg _)
  rw [syncLimit,le_div_iff₀ (by positivity),← exp_le_exp]
  rw [exp_add,exp_add,exp_log hK,exp_natCast_mul,exp_log (by positivity),mul_div_assoc,
    mul_pow]
  rw [← exp_natCast_mul] at h₂
  push_cast at h₂
  convert h₂ using 1 <;> ring_nf

end Barrier.Law
