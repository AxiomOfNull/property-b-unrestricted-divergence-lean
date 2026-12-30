import Barrier.Weighted

noncomputable section
namespace Barrier
open Finset ErdosAsymptotic.Grid
variable {Ω H : Type*} [Fintype Ω]

theorem pay_fibers (key : Ω → H) [DecidableEq H] (W : Ω → ℝ) (Q : Ω → Prop) :
    ∑ h ∈ univ.image key, E (fun x => W x * bit (key x = h ∧ Q x)) =
    E (fun x => W x * bit (Q x)) := by
  rw [← E_sum (univ.image key) (fun x h => W x * bit (key x = h ∧ Q x))]
  congr 1
  ext x
  rw [sum_eq_single_of_mem (key x) (mem_image_of_mem key (mem_univ x))]
  · simp
  · intro h _ hh
    rw [bit_neg (fun he : key x = h ∧ Q x => hh he.1.symm),mul_zero]

variable {V U ι : Type*} [Fintype V] [DecidableEq V] [Fintype U] [Nonempty U]
  [Fintype ι] [DecidableEq ι]

/-- Arbitrary history-dependent deterministic contact tests. For example,
pay the fourth label from the same revealed history before forgetting the
restriction on low total opportunity. No conditioning on P is used. -/
theorem adaptive_history (S : V → Prop) (r : ℕ → V → U → H) (t : ℕ)
    (P Q : (V → U) → Prop) (W : (V → U) → ℝ) (hW : ∀ x, 0 ≤ W x)
    (keep : ι → Prop) [DecidablePred keep]
    (small : Fintype.card ι ≤ 4) (c : ℝ) (hc : 1 ≤ c)
    (cert : ∀ x, P x →
      let R := past S r t x
      ∃ (Z : ι → Finset V) (L : ℕ → V → U → Prop) (Y : V → U → Prop),
        (∀ a b, a ≤ b → ∀ v u, L a v u → L b v u) ∧
        (∀ i (k : ℕ), 0 < k → ∀ v ∈ Z i, probAt R v (L (70*k) v) ≤ c*k*probAt R v (Y v)) ∧
        (∀ y, box R y → P y → Adaptive Z L y) ∧
        (∀ y, box R y → Quick Z Y keep y → Q y) ∧
        (∀ y, box R y → Q y → (∏ i, KeptFee R Z Y keep i) ≤ W y)) :
    pr P ≤ (120*c)^Fintype.card ι * E (fun x => W x * bit (Q x)) := by
  classical
  have hc' : 0 < c := by linarith
  let key := part S r t
  rw [← fiber_sum key P, ← pay_fibers key W Q,mul_sum]
  refine sum_le_sum fun h _ => ?_
  by_cases he : ∃ x, key x = h ∧ P x
  · obtain ⟨x,rfl,hx⟩ := he
    obtain ⟨Z,L,Y,hm,hcap,hA,hQ,hp⟩ := cert x hx
    let R := past S r t x
    have hcell (y) : box R y ↔ key y = key x := past_eq _ _ _ _ _
    have h₁ : pr (fun y => key y = key x ∧ P y) ≤ joint R (Adaptive Z L) := by
      refine pr_mono fun y hy => ?_
      have hb := (hcell y).mpr hy.1
      exact ⟨hb,hA y hb hy.2⟩
    refine h₁.trans ((weighted_adaptive R Z L Y keep hm small c hc hcap).trans ?_)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold joint pr
    rw [← exp_mul]
    refine E_mono fun y => ?_
    by_cases hh : box R y ∧ Quick Z Y keep y
    · have hy := hQ y hh.1 hh.2
      rw [bit_pos hh,bit_pos (And.intro ((hcell y).mp hh.1) hy),mul_one,mul_one]
      exact hp y hh.1 hy
    · rw [bit_neg hh,mul_zero]
      exact mul_nonneg (hW _) (bit_nn _)
  · have eq : pr (fun y => key y = h ∧ P y) = 0 := by
      have hz (y) : bit (key y = h ∧ P y) = 0 := bit_neg fun hy => he ⟨y,hy⟩
      simp [pr,hz,E]
    rw [eq]
    exact mul_nonneg (by positivity) (E_nn fun x => mul_nonneg (hW x) (bit_nn _))

end Barrier
