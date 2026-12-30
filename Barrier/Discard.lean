import Barrier.Arrays

noncomputable section
namespace Barrier.Array
open ErdosAsymptotic.Grid Finset Real
variable {V X : Type} [DecidableEq V] [Fintype X] [Fintype V]
    (μ : Law X) (E : X → Finset V)

def rare (J : Finset V) (z : X × X) :=
  ∃ v, v ∉ J ∧ v ∈ E z.1 ∧ v ∈ E z.2

theorem rare_prob {n δ : ℝ} (hn : 0 < n) (hd : 0 < δ) (hs : ∀ x, ((E x).card:ℝ) ≤ n) :
    prob (μ.pair μ) (rare E (high μ E n δ)) ≤ δ := by
  let H := high μ E n δ
  have he (z) : bit (rare E H z) ≤ ∑ v ∈ Hᶜ, member E v z.1 * member E v z.2 := by
    have h₀ (v) (_ : v ∈ Hᶜ) : 0 ≤ member E v z.1 * member E v z.2 := mul_nonneg (bit_nn _) (bit_nn _)
    by_cases h : rare E H z
    · rw [bit_pos h]
      obtain ⟨v,hv,h₁,h₂⟩ := h
      refine le_trans ?_ (single_le_sum h₀ (mem_compl.mpr hv))
      simp only [member,bit_pos h₁,bit_pos h₂,one_mul,le_refl]
    · rw [bit_neg h]; exact sum_nonneg h₀
  refine (Law.mono (μ.pair μ) he).trans ?_
  rw [Law.sum (μ.pair μ) Hᶜ (fun z v => member E v z.1 * member E v z.2)]
  have h : ∑ v ∈ Hᶜ, marginal μ E v ≤ n :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => μ.nonneg fun _ => bit_nn _)).trans
      (marginal_sum μ E hs)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ δ/n)).trans_eq
    (div_mul_cancel₀ _ hn.ne'))
  rw [mul_sum]
  apply sum_le_sum
  intro v hv
  have hu := lt_of_not_ge fun h => mem_compl.mp hv ((is_high μ E n δ v).mpr h)
  simp only [Law.pair_avg,Law.mul,Law.mul']
  exact mul_le_mul_of_nonneg_right hu.le (μ.nonneg fun _ => bit_nn _)

theorem discard (J : Finset V) (n L : ℝ) (s : ℕ) :
    tailSq μ E (fun _ => True) n s L ≤ tailSq μ E (fun v => v ∈ J) n s L +
      (μ.pair μ).avg (fun z => bit (rare E J z) * common E z ^ s) := by
  let bad (w : Tuple V s) := L < n^s * inclusion μ E s w
  let extra (z : X × X) w := bit (rare E J z) * (occurs E s w z.1 * occurs E s w z.2)
  have h (z) : bit (rare E J z) * common E z ^ s = ∑ w, extra z w := by
    unfold extra
    rw [← mul_sum,full_sum]
  simp_rw [h]
  rw [Law.sum _ univ extra,tailSq,tailSq,← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  rw [inc_sq,← Law.mul,← Law.mul,← Law.add]
  refine Law.mono _ fun z => ?_
  unfold extra
  rw [← add_mul]
  by_cases hx : ∀ v ∈ unpack s w, v ∈ E z.1
  case neg => simp only [occurs,bit_neg hx,zero_mul,mul_zero,le_refl]
  by_cases hy : ∀ v ∈ unpack s w, v ∈ E z.2
  case neg => simp only [occurs,bit_neg hy,mul_zero,le_refl]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (bit_nn _) (bit_nn _))
  by_cases hbad : valid (fun _ => True) s w ∧ bad w
  · rw [bit_pos hbad]
    by_cases hr : rare E J z
    · rw [bit_pos hr]; exact le_add_of_nonneg_left (bit_nn _)
    · have hgood : valid (fun v => v ∈ J) s w ∧ bad w := by
        refine ⟨⟨hbad.1.1,?_⟩,hbad.2⟩
        intro v hv
        by_contra hv'
        exact hr ⟨v,hv',hx v hv,hy v hv⟩
      rw [bit_pos hgood]
      exact le_add_of_nonneg_right (bit_nn _)
  · rw [bit_neg hbad]; exact add_nonneg (bit_nn _) (bit_nn _)

theorem discard_total {n δ : ℝ} (hn : 0 < n) (hd : 0 < δ)
    (hs : ∀ x, ((E x).card:ℝ) ≤ n) (s : ℕ) (L : ℝ) {e : ℝ} (he : 0 ≤ e)
    (hm : δ * (μ.pair μ).avg (fun z => common E z ^ (s*2)) ≤ e^2) :
    tailSq μ E (fun _ => True) n s L ≤ tailSq μ E (fun v => v ∈ high μ E n δ) n s L + e := by
  refine (discard μ E _ n L s).trans (add_le_add le_rfl (le_of_sq_le_sq ?_ he))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (rare_prob μ E hn hd hs)
    (Law.nonneg _ (f := fun z => common E z ^ (s*2)) (fun z => by unfold common; positivity))).trans hm)
  apply Law.cs
  · exact fun _ => bit_nn _
  · intro z; unfold common; positivity
  intro z
  rw [mul_pow,pow_mul]
  unfold bit
  split <;> simp

end Barrier.Array
