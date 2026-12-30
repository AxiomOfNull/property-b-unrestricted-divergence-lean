import Barrier.Discard

noncomputable section
namespace Barrier.Array
open ErdosAsymptotic.Grid Finset
variable {V X : Type} [DecidableEq V] [Fintype V]

theorem split_sum (J : Finset V) (f : V → ℝ) :
    ∑ v, f v = (∑ v ∈ J, f v) + ∑ v ∈ Jᶜ, f v := (sum_add_sum_compl J f).symm

/-- Kept points have mass 1/(D n²). The remaining alphabet shares a
single residual probability and can be treated as one blank. -/
theorem padding (E : X → Finset V) (J : Finset V) (hc : Jᶜ.Nonempty)
    {n D : ℝ} (hn : 0 < n) (hD : 0 < D) (hs : ∀ x, ((E x).card:ℝ) ≤ n)
    (hj : (J.card:ℝ) * (1/(D*n^2)) ≤ 1/2) :
    ∃ q : Channel X V, (∀ v ∈ J, q.base.p v = 1/(D*n^2)) ∧
      (∀ x, ∀ v ∈ J, q.g x v = (D*n)*member E v x) ∧
      ∀ z, q.energy z ≤ D * common E z + 4 := by
  let d := 1/(D*n^2)
  let B := 1 - (J.card:ℝ)*d
  have hb : 1/2 ≤ B := by unfold B d; linarith
  have hb' : 0 < B := by linarith
  have hc' : 0 < (Jᶜ.card:ℝ) := by exact_mod_cast card_pos.mpr hc
  let p v := if v ∈ J then d else B/Jᶜ.card
  have hp (v) : 0 < p v := by unfold p d; split <;> positivity
  have he : (∑ v ∈ Jᶜ, p v) = B := by
    rw [sum_congr rfl (g := fun _ => B/Jᶜ.card) (fun _ hv => ite_eq_right (mem_compl.mp hv)),
      sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hc'.ne']
  have hu : ∑ v, p v = 1 := by
    rw [split_sum J,he,sum_congr rfl (g := fun _ => d) (fun _ hv => ite_eq_left hv),
      sum_const,nsmul_eq_mul]
    unfold B; ring
  let ν : Law V := ⟨p,fun v => (hp v).le,hu⟩
  let m (x) := ∑ v ∈ J, member E v x
  have hmass (x) : 0 ≤ m x ∧ m x ≤ n := by
    refine ⟨sum_nonneg fun _ _ => bit_nn _,?_⟩
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun _ _ _ => bit_nn _)).trans ?_
    exact (sum_member (E x)).trans_le (hs x)
  let t x := (1-m x/n)/B
  have ht (x) : 0 ≤ t x ∧ t x ≤ 2 := by
    unfold t
    exact ⟨div_nonneg (sub_nonneg.mpr ((div_le_one hn).mpr (hmass x).2)) hb'.le,
      (div_le_iff₀ hb').mpr (by linarith [div_nonneg (hmass x).1 hn.le])⟩
  let g x v := if v ∈ J then (D*n)*member E v x else t x
  have hg (x v) : 0 ≤ g x v := by
    unfold g
    split
    · exact mul_nonneg (by positivity) (bit_nn _)
    · exact (ht _).1
  have hν (x) : ν.avg (g x) = 1 := by
    change ∑ v, p v * g x v = 1
    rw [split_sum J]
    have h₁ (v) (hv : v ∈ J) : p v * g x v = member E v x * (1/n) := by
      simp only [p,g,hv,ite_true,d]
      field_simp
    have h₂ (v) (hv : v ∈ Jᶜ) : p v * g x v = p v * t x := by simp [g,mem_compl.mp hv]
    rw [sum_congr rfl h₁,sum_congr rfl h₂,← sum_mul,← sum_mul,he]
    change m x * (1/n) + B * ((1-m x/n)/B) = 1
    rw [mul_div_cancel₀ _ hb'.ne']; ring
  refine ⟨⟨ν,hp,g,hg,hν⟩,fun _ hv => ite_eq_left hv,fun _ _ hv => ite_eq_left hv,?_⟩
  intro z
  change (∑ v, p v * (g z.1 v * g z.2 v)) ≤ _
  rw [split_sum J]
  apply add_le_add
  · have h (v) (hv : v ∈ J) : p v * (g z.1 v * g z.2 v) =
        D * (member E v z.1 * member E v z.2) := by
      simp only [p,g,hv,ite_true,d]
      field_simp
    rw [sum_congr rfl h,← mul_sum,← member_sum]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ J)
      (fun _ _ _ => mul_nonneg (bit_nn _) (bit_nn _))) hD.le
  · refine (sum_le_sum (g := fun v => p v * 4) ?_).trans ?_
    · intro v hv
      apply mul_le_mul_of_nonneg_left _ (hp _).le
      simp only [g,mem_compl.mp hv,ite_false]
      exact (mul_le_mul (ht _).2 (ht _).2 (ht _).1 (by norm_num)).trans (by norm_num)
    · rw [← sum_mul,he]
      have hd : 0 ≤ (J.card:ℝ)*d := by unfold d; positivity
      unfold B; linarith
end Barrier.Array
