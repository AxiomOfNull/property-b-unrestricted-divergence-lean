import Barrier.Regular

noncomputable section
namespace Barrier.Base
variable {X Y : Type} [Fintype X] [Fintype Y] (p : Base X) (q : Law Y)
    (P : X → ℕ) (f : X → Y → ℝ)

theorem iterate {ζ : ℝ} (hz : 0 < ζ) (n : ℕ) {M : ℕ} (hb : ∀ x, P x < M) :
    ∃ Q : X → ℕ, (∀ x, Q x < 2^n*M) ∧ Refines P Q ∧
      (Pack.Cut p.law q (p.res Q f) ζ ∨ p.loss q Q f + n*ζ^2 ≤ p.loss q P f) := by
  induction n with
  | zero => exact ⟨P,by simpa, self_refines _,Or.inr (by simp)⟩
  | succ n ih =>
    obtain ⟨Q,hQ,hr,h⟩ := ih
    by_cases hq : Pack.Cut p.law q (p.res Q f) ζ
    · refine ⟨Q,fun x => (hQ x).trans_le ?_,hr,Or.inl hq⟩
      rw [pow_succ, mul_assoc]; gcongr; omega
    obtain ⟨R,hR,h₁,h₂⟩ := p.increment q Q f hz hq hQ
    refine ⟨R,fun x => by rw [pow_succ',mul_assoc]; exact hR x,chain hr h₁,Or.inr ?_⟩
    rw [Nat.cast_succ]
    linarith only [h.resolve_left hq,h₂]

theorem regular {ζ : ℝ} (hz : 0 < ζ) {n M : ℕ} (hn : 1 < n*ζ^2)
    (hb : ∀ x, P x < M) (hf : ∀ x y, |f x y| ≤ 1) :
    ∃ Q : X → ℕ, (∀ x, Q x < 2^n*M) ∧ Refines P Q ∧ Pack.Cut p.law q (p.res Q f) ζ := by
  obtain ⟨Q,hQ,hr,h⟩ := p.iterate q P f hz n hb
  refine ⟨Q,hQ,hr,h.resolve_right ?_⟩
  have h₀ : 0 ≤ p.loss q Q f := p.norm_nn q _
  rw [p.energy q f P]
  linarith only [hn,h₀,p.norm_one q f hf,p.norm_nn q (p.mean P f)]

theorem residual_inner : p.loss q P f = p.inner q (p.res P f) f := by
  have h := p.inner_project q P f (p.mean P f) (p.measurable P f (self_refines P))
  have he : p.inner q (p.mean P f) f = p.inner q f (p.mean P f) := by
    unfold inner; simp_rw [mul_comm (p.mean P f _ _)]
  have hm : p.inner q (p.mean P f) (p.mean P f) = p.norm q (p.mean P f) := by
    simp only [inner,norm,sq]
  rw [energy]
  simp only [inner,res,sub_mul,Law.sub,← sq]
  exact congrArg (fun u => p.norm q f - u) (hm.symm.trans (h.trans he.symm))

omit [Fintype Y] in
theorem mean_range (hf : ∀ x y, 0 ≤ f x y ∧ f x y ≤ 1) (x y) :
    0 ≤ p.mean P f x y ∧ p.mean P f x y ≤ 1 :=
  ⟨Law.nonneg _ fun u => (hf u y).1,
    (Law.mono _ (g := fun _ => 1) (fun u => (hf u y).2)).trans_eq (Law.const _ _)⟩

end Barrier.Base
