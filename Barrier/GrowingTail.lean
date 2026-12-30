import Barrier.GrowingSum
import Barrier.DepthTail

noncomputable section
namespace Barrier.Close
open Rows Factory Finset ErdosAsymptotic.Grid Real Restrict ShortCut Arena
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
    {S : Board V I} {q : Rates} {rows : Bool → Finset I} {c : Bool}
    {n k U T R t u w j s J l : ℕ} [NeZero (size n k)] {A η X B g : ℝ}

open Filter

theorem ramp (d : ℕ) : Summable (fun j : ℕ => ((j:ℝ)+1)^d * exp (-(j:ℝ)/20)) := by
  let q := exp (-1/20)
  have hq : ‖q‖ < 1 := by
    unfold q;rw [Real.norm_of_nonneg (exp_pos _).le,exp_lt_one_iff];norm_num
  have hs := (summable_nat_add_iff 1).mpr (summable_pow_mul_geometric_of_norm_lt_one d (r:=q) hq)
  refine (hs.mul_right (exp (1/20))).congr ?_
  intro j
  simp only [q,Nat.cast_add,Nat.cast_one,← Real.exp_nat_mul,mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem summable_triple (A : ℝ) : Summable (tripleCost A) := by
  refine ((ramp 6).mul_left
    (2*(2*(288*400^2*4*(400^3*403*overhead*(8*A^2)*(100*exp 10))*161)))).congr ?_
  intro j
  simp only [tripleCost,tripleFee,price,wide,saving,sub_eq_add_neg,Real.exp_add,neg_div]
  ring

theorem uniform_tail {f : ℕ → ℝ} (hs : Summable f) (hf : ∀ i, 0 ≤ f i)
    {ε : ℝ} (he : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ J : ℕ, ∑ i ∈ Icc m J, f i ≤ ε := by
  obtain ⟨m₀,hm⟩ := eventually_atTop.1 (hs.hasSum.tendsto_sum_nat.eventually
    (Ioi_mem_nhds (show (∑' i, f i)-ε < ∑' i, f i by linarith)))
  refine ⟨m₀,fun m h J => ?_⟩
  have hd : Disjoint (range m) (Icc m J) :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_range.mp h₁).not_ge (mem_Icc.mp h₂).1
  have hh := hs.sum_le_tsum (range m ∪ Icc m J) (fun i _ => hf i)
  rw [sum_union hd] at hh
  have ht : (∑' i, f i)-ε < ∑ i ∈ range m, f i := hm m h
  linarith only [ht,hh]

theorem triple_tail (A : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ l : ℕ, 100 ≤ l ∧ ∀ J : ℕ, ∑ j ∈ Icc (l+1) J, tripleCost A j ≤ ε := by
  obtain ⟨m,hm⟩ := uniform_tail (summable_triple A) (fun j => by
    have := triple_nn A j;unfold tripleCost;positivity) he
  exact ⟨m+100,by omega,hm _ (by omega)⟩

end Barrier.Close
