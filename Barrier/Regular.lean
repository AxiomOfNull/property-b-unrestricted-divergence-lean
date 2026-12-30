import Barrier.Loss

noncomputable section
namespace Barrier.Base
variable {X Y : Type} [Fintype X] [Fintype Y] (p : Base X) (q : Law Y)
    (P : X → ℕ) (f : X → Y → ℝ)

theorem witness (g : X → Y → ℝ) {ζ : ℝ} (h : ¬Pack.Cut p.law q g ζ) :
    ∃ (S : X → Prop) (b : Y → ℝ), (∀ y, 0 ≤ b y ∧ b y ≤ 1) ∧
      ζ < p.inner q g (fun x y => ErdosAsymptotic.Grid.bit (S x) * b y) := by
  classical
  unfold Pack.Cut at h
  push Not at h
  obtain ⟨a,b,A,B,ha,hb,h⟩ := h
  have nonempty {W : Type} [Fintype W] (μ : Law W) : Nonempty W := by
    by_contra! h
    have hu := μ.unit
    simp at hu
  obtain ⟨x⟩ := nonempty p.law
  obtain ⟨y⟩ := nonempty q
  have hA : 0 < A := by
    by_contra! hA
    have hz (x) : a x = 0 := le_antisymm ((ha x).2.trans hA) (ha x).1
    have e : A = 0 := le_antisymm hA ((ha x).1.trans (ha x).2)
    simp [e,hz] at h
  have hB : 0 < B := by
    by_contra! hB
    have hz (y) : b y = 0 := le_antisymm ((hb y).2.trans hB) (hb y).1
    have e : B = 0 := le_antisymm hB ((hb y).1.trans (hb y).2)
    simp [e,hz] at h
  let w (x) := q.avg fun y => g x y * b y
  let S (x) := 0 < w x
  refine ⟨S,fun y => b y/B,fun y => ⟨div_nonneg (hb y).1 hB.le,
    (div_le_one hB).mpr (hb y).2⟩,?_⟩
  apply lt_of_mul_lt_mul_right _ (mul_pos hA hB).le
  rw [← mul_assoc ζ A B]
  refine h.trans_le ?_
  unfold inner
  rw [← Law.mul']
  apply Law.mono
  intro u
  have eq (c : ℝ) : q.avg (fun y => g u y * (c * b y)) = c * w u := by
    unfold w
    simp_rw [mul_left_comm (g u _) c]
    rw [Law.mul]
  rw [eq]
  have he : q.avg (fun y => g u y * (ErdosAsymptotic.Grid.bit (S u) * (b y/B))) * (A*B) =
      (ErdosAsymptotic.Grid.bit (S u)*A) * w u := by
    rw [← eq,← Law.mul']
    congr 1
    funext y
    field_simp
  rw [he]
  by_cases hs : S u
  · rw [ErdosAsymptotic.Grid.bit_pos hs,one_mul]
    exact mul_le_mul_of_nonneg_right (ha u).2 (le_of_lt hs)
  · rw [ErdosAsymptotic.Grid.bit_neg hs,zero_mul,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (ha u).1 (le_of_not_gt hs)

open ErdosAsymptotic.Grid in
theorem increment {ζ : ℝ} (hz : 0 < ζ) (h : ¬Pack.Cut p.law q (p.res P f) ζ)
    {M : ℕ} (hb : ∀ x, P x < M) :
    ∃ Q : X → ℕ, (∀ x, Q x < 2*M) ∧ Refines P Q ∧ p.loss q Q f + ζ^2 ≤ p.loss q P f := by
  classical
  obtain ⟨S,b,hb',hw⟩ := p.witness q _ h
  let Q x := 2*P x + if S x then 1 else 0
  let g x y := bit (S x)*b y
  have he (x x') (hh : Q x = Q x') : P x = P x' ∧ (S x ↔ S x') := by
    unfold Q at hh
    split_ifs at hh <;> first | omega | simp_all
  have hr : Refines P Q := fun x y h => (he x y h).1
  have hg (y) : Meas Q (fun x => g x y) := by
    intro u v hh
    simp only [g,(he _ _ hh).2]
  have hn : p.norm q g ≤ 1 := p.norm_one q g fun u v => by
    by_cases hu : S u
    · simp only [g,bit_pos hu,one_mul,abs_of_nonneg (hb' v).1]
      exact (hb' v).2
    · simp [g,bit_neg hu]
  refine ⟨Q,fun x => by have := hb x; unfold Q; split <;> omega,hr,?_⟩
  let d x y := p.mean Q f x y - p.mean P f x y
  have e : p.inner q d g = p.inner q (p.res P f) g := by
    simp only [inner,d,res,sub_mul,Law.sub]
    exact congrArg (fun u => u - p.inner q (p.mean P f) g) (p.inner_project q Q f g hg)
  have hh := (p.inner_sq q d g).trans (mul_le_of_le_one_right (p.norm_nn q _) hn)
  rw [e] at hh
  have hx : ζ^2 ≤ p.norm q d := (pow_le_pow_left₀ hz.le hw.le _).trans hh
  exact add_le_of_le_sub_left (hx.trans_eq (p.difference q P f hr))

end Barrier.Base
