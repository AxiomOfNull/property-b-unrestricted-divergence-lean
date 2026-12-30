import Barrier.Arrival
noncomputable section
namespace Barrier.Plant
open Finset ErdosAsymptotic.Grid
variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [Nonempty U]
  {τ : V → U → ℕ} {r : V → ℝ} {L t : ℕ}

theorem factor {Ω : Type*} [Fintype Ω] (a : ℝ) (g : Ω → ℝ) :
    E (fun x => a * g x) = a * E g := by rw [E,E,← mul_sum,mul_div_assoc]

theorem weight (hm : Mesh τ r L) (ht : t < L) (S : Finset V) (v : V) (hv : v ∈ S) :
    pr (box (cell τ (t+1) S)) * r v ≤
    2 * pr (fun y => box (cell τ (t+1) S) y ∧ alone (arrives τ t) v y) := by
  obtain ⟨h₁,h₂⟩ := hm t ht
  refine le_trans ?_ (single _ _ _ ((sum_le_sum ?_).trans h₂))
  · apply mul_le_mul_of_nonneg_left _ (pr_nn _)
    rw [hazard,if_pos hv,h₁]
    let p := pr (arrives τ t v)
    let q := pr (fun u => τ v u ≤ t+1)
    have hp : 0 ≤ p := pr_nn _
    have hpq : p ≤ q := pr_mono fun u h => le_of_eq h
    have hq : q ≤ 1 := (pr_mono (B := fun _ => True) (fun _ _ => trivial)).trans_eq
      (by simp [pr,bit])
    rcases hp.eq_or_lt with h|h
    · change p ≤ p/q
      simp [← h]
    exact (le_div_iff₀ (h.trans_le hpq)).mpr (mul_le_of_le_one_right hp hq)
  · intro w _
    rw [hazard,h₁]
    split
    · exact le_rfl
    · exact div_nonneg (pr_nn _) (pr_nn _)

def loss (r : V → ℝ) (f : Finset V → ℝ) (S : Finset V) :=
  ∑ v, r v * (f S - f (S.erase v))

theorem pay (hm : Mesh τ r L) (ht : t < L) (S : Finset V)
    {f : Finset V → ℝ} (hf : Monotone f) :
    E (fun y => loss r f (mask τ (t+1) y) * bit (mask τ (t+1) y = S)) ≤
    2 * E (fun y => (f (mask τ (t+1) y) - f (mask τ t y)) * bit (mask τ (t+1) y = S)) := by
  let R := cell τ (t+1) S
  let A := arrives τ t
  let d (v : V) := f S - f (S.erase v)
  have he (y) : loss r f (mask τ (t+1) y) * bit (mask τ (t+1) y = S) =
      loss r f S * bit (box R y) := by
    rw [cell_eq]
    by_cases h : mask τ (t+1) y = S
    · rw [h]
    · rw [bit_neg h,mul_zero,mul_zero]
  simp_rw [he]
  rw [factor,mul_comm]
  change pr (box R) * (∑ v, r v * d v) ≤ _
  calc
    _ ≤ 2 * ∑ v, d v * pr (fun y => box R y ∧ alone A v y) := by
      rw [mul_sum,mul_sum]
      refine sum_le_sum fun v _ => ?_
      by_cases hv : v ∈ S
      · have h := mul_le_mul_of_nonneg_left (weight hm ht S v hv)
          (show 0 ≤ d v from sub_nonneg.mpr (hf (erase_subset _ _)))
        unfold R A
        linarith only [h]
      · simp [d,erase_eq_of_notMem hv]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      unfold pr
      simp_rw [← factor]
      rw [← E_sum _ (fun y v => d v * bit (box R y ∧ alone A v y))]
      refine E_mono fun y => ?_
      by_cases hex : ∃ v, box R y ∧ alone A v y
      · obtain ⟨v,hr,ha⟩ := hex
        have hS := (cell_eq τ _ S y).mp hr
        rw [sum_eq_single_of_mem v (mem_univ v),bit_pos ⟨hr,ha⟩,bit_pos hS,mul_one,mul_one,hS]
        · refine sub_le_sub_left (hf ?_) _
          intro w hw
          have ht' := (mem_filter.mp hw).2
          have hne : w ≠ v := fun hh => by
            subst w
            have h : τ v (y v) = t+1 := ha.1
            omega
          exact mem_erase.mpr ⟨hne,(hr w).mp (Nat.le_succ_of_le ht')⟩
        · intro w _ hw
          rw [bit_neg (fun h => ha.2 _ hw h.2.1),mul_zero]
      · rw [sum_eq_zero (fun v _ => by rw [bit_neg (fun h => hex ⟨v,h⟩),mul_zero])]
        refine mul_nonneg (sub_nonneg.mpr (hf ?_)) (bit_nn _)
        exact fun w hw => mem_filter.mpr ⟨mem_univ _,Nat.le_succ_of_le (mem_filter.mp hw).2⟩

end Barrier.Plant
