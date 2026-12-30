module
public import Asymptotic.Failure
public import Asymptotic.Support
public import Asymptotic.Three

@[expose] public section
noncomputable section
namespace ErdosAsymptotic
open Colour

private theorem extract_bound {k : ℕ} {C m : ℝ} (hk : 0 < k)
    (hC : 1 ≤ C) (hm : 0 ≤ m) (h : 1 ≤ 1/2 + C * m^2 * (1/4:ℝ)^k / k) :
    (1 / Real.sqrt (2*C)) * scale k ≤ m := by
  have hC' : 0 < C := by linarith
  have h₀ : (scale k)^2 ≤ 2*C*m^2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (1/4:ℝ)^k / k)
    calc
      _ = 1 := by rw [← mul_div_assoc,scale_normalized hk]
      _ ≤ 2 * (C * m^2 * (1/4:ℝ)^k / k) := by linarith only [h]
      _ = _ := by ring
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  have hs : 0 ≤ Real.sqrt (2*C) * m := by positivity
  have he : (Real.sqrt (2*C) * m)^2 = 2*C*m^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  nlinarith only [hs,h₀,he]

/-- A single constant works for every family and every list assignment at
every rank at or beyond the explicit threshold. -/
theorem flagship_at_threshold :
    ∃ c : ℝ, 0 < c ∧ ∀ k ≥ thresholdK, Bound901 c k ∧ Bound629 c k := by
  classical
  obtain ⟨C,hC,h⟩ := obstruction
  have hC' : 0 < C := by linarith
  refine ⟨1 / Real.sqrt (2*C),by positivity,?_⟩
  intro k hk
  have hk' : 0 < k := lt_of_lt_of_le (Nat.ceil_pos.mpr (Real.exp_pos 200)) hk
  suffices h₁ : Bound901 (1 / Real.sqrt (2*C)) k from ⟨h₁,bound629_of_bound901 h₁⟩
  apply (bound901_iff_finite _ _).mpr
  intro V _ H hu bad
  exact extract_bound hk' hC (Nat.cast_nonneg _) (h hk hu bad)

theorem flagship : Flagship := by
  obtain ⟨c,hc,h⟩ := flagship_at_threshold
  exact ⟨c,hc,thresholdK,h⟩

theorem target901 : Target901 := flagship_iff_target901.mp flagship

theorem target629 : Target629 := target629_of_target901 target901

end ErdosAsymptotic
