import Barrier.TwoTests
import Asymptotic.SumAll

noncomputable section
namespace Barrier.Deep
open Real Finset Filter

theorem summable_depth (A : ℝ) : Summable (fun u : ℕ => depthCost A u * 161) := by
  let q := exp (-2)
  have hq : ‖q‖ < 1 := by
    unfold q;rw [Real.norm_of_nonneg (exp_pos _).le,exp_lt_one_iff];norm_num
  have hs (j : ℕ) := summable_pow_mul_geometric_of_norm_lt_one j (r:=q) hq
  refine ((((hs 2).mul_left 6).add (((hs 1).mul_left 7).add (hs 0))).mul_left
    (3*(2*A^2*exp 3)*161)).congr ?_
  intro u
  have hh : exp (3-2*(u:ℝ)) = exp 3*q^u := by
    unfold q
    rw [← Real.exp_nat_mul,← Real.exp_add]
    congr 1;ring
  simp only [depthCost,rate,hh]
  ring

theorem depth_tail (A : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ n k U T : ℕ,
      jamCost A n k U T m ≤ zeroCost A n k U T + ε := by
  let f (u : ℕ) := depthCost A u*161
  have hs : Summable f := summable_depth A
  have hlim := hs.hasSum.tendsto_sum_nat
  obtain ⟨m₀,hm⟩ := eventually_atTop.1 (hlim.eventually
    (Ioi_mem_nhds (show (∑' i, f i)-ε < ∑' i, f i by linarith)))
  refine ⟨m₀,fun m h n k U T => add_le_add le_rfl ?_⟩
  have hd : Disjoint (range m) (Icc m (U+T)) :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_range.mp h₁).not_ge (mem_Icc.mp h₂).1
  have hh := hs.sum_le_tsum (range m ∪ Icc m (U+T)) (fun _ _ =>
    mul_nonneg (coeff_nn A _) (by norm_num : (0:ℝ) ≤ 161))
  rw [sum_union hd] at hh
  have ht : (∑' i, f i)-ε < ∑ i ∈ range m, f i := hm m h
  change ∑ i ∈ Icc m (U+T), f i ≤ ε
  linarith only [ht,hh]

end Barrier.Deep
