import Barrier.Span
noncomputable section
namespace Barrier.Plant
open Finset
variable {V R : Type} [Fintype V] [DecidableEq V] (T : Finset R) (A : R → Finset V)
  (r : V → ℝ) (S : Finset V)

def omitted (v : V) := (ready T A S).filter fun i => v ∉ A i

theorem count_loss (hr : ∀ v, 1 ≤ r v) (v : V) {i : R} (hi : i ∈ omitted T A S v) :
    ((ready T A S).card:ℝ) / (1+(ready T A S).card) -
      ((omitted T A S v).card:ℝ) / (1+(omitted T A S v).card) ≤ countPrice T A r S i := by
  let f := pin (A i) (curve T A (fun _ => 1) 1)
  have hf : Monotone f := fun _ _ h => (curve_good T A (fun _ => zero_le_one) one_pos).1
    (union_subset_union h Subset.rfl)
  have h : A i ⊆ S := (mem_filter.mp (mem_filter.mp hi).1).2
  have he : ready T A (S.erase v ∪ A i) = omitted T A S v := by
    rw [erased T A (A i) S v h]
    simp [omitted,(mem_filter.mp hi).2]
  have hp (w) : 0 ≤ f S - f (S.erase w) := sub_nonneg.mpr (hf (erase_subset _ _))
  have h₁ : f S - f (S.erase v) ≤ countPrice T A r S i :=
    (le_mul_of_one_le_left (hp v) (hr v)).trans (single_le_sum
      (f:=fun w => r w * (f S - f (S.erase w)))
      (fun w _ => mul_nonneg (zero_le_one.trans (hr w)) (hp w)) (mem_univ v))
  simpa only [f,pin,curve,load,union_eq_left.mpr h,he,sum_const,nsmul_eq_mul,mul_one] using h₁

theorem varying (hr : ∀ v, 1 ≤ r v) {b : ℝ} (hb : 0 < b)
    (v : V) {i j : R} (hi : i ∈ ready T A S) (hj : j ∈ ready T A S)
    (hu : v ∈ A i) (hv : v ∉ A j) :
    1/8 ≤ expenses T A r S b := by
  let U : ℝ := (ready T A S).card
  let K : ℝ := (omitted T A S v).card
  have hr' (w) := zero_le_one.trans (hr w)
  have hK : 1 ≤ K := by
    unfold K
    exact_mod_cast (show 1 ≤ (omitted T A S v).card from
      card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,hv⟩⟩)
  have hU : 1 ≤ U := by
    unfold U
    exact_mod_cast (show 1 ≤ (ready T A S).card from card_pos.mpr ⟨j,hj⟩)
  have aux {a : ℝ} (h : ∀ k ∈ omitted T A S v, a ≤ bill T A r b S k) :
      K * a ≤ expenses T A r S b := by
    have hh := (sum_le_sum h).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun k _ _ => bill_nn T A r hr' hb S k))
    rw [sum_const,nsmul_eq_mul] at hh
    exact hh
  by_cases h : 2*K ≤ U
  · refine le_trans ?_ (aux (a:=U/(1+U)-K/(1+K))
      (fun k hk => (count_loss T A r S hr v hk).trans (covers T A r hr' hb S k).2.2))
    have h₁ : 0 < 1+U := by linarith
    have h₂ : 0 < 1+K := by linarith
    rw [div_sub_div _ _ h₁.ne' h₂.ne',← mul_div_assoc,le_div_iff₀ (mul_pos h₁ h₂)]
    nlinarith only [hU,hK,mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ K),
      mul_le_mul_of_nonneg_left hU (by linarith : 0 ≤ K-1),
      mul_le_mul_of_nonneg_left hK (by linarith : 0 ≤ U-1)]
  have hp : 0 < U := by linarith
  refine le_trans (b:=K*(1/4/U)) ?_ (aux ?_)
  · rw [← mul_div_assoc,le_div_iff₀ hp]; linarith
  intro k hk
  have hh := (mem_filter.mp hk).1
  let M := load T A (dist A r (A k)) S
  have hm : 1 ≤ M := by
    have hm : 1 ≤ ((A i \ A k).card:ℝ) := by
      exact_mod_cast (show 1 ≤ (A i \ A k).card from
        card_pos.mpr ⟨v,mem_sdiff.mpr ⟨hu,(mem_filter.mp hk).2⟩⟩)
    exact (hm.trans (ds A r hr (A k) i)).trans
      (single_le_sum (f:=dist A r (A k)) (fun x _ => dnn A r hr' _ x) hi)
  have hz : 1/2 ≤ M/(1+M) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  refine le_trans ?_ (covers T A r hr' hb S k).2.1
  rw [div_le_iff₀ hp,mul_comm]
  refine le_trans ?_ (scale T A r hr' one_pos hh)
  change 1/4 ≤ 1*(M/(1+M))^2
  nlinarith

end Barrier.Plant
