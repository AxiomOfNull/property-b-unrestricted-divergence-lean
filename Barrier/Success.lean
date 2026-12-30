import Barrier.RegularGrid

noncomputable section
namespace Barrier.Rows
open Finset ErdosAsymptotic.Grid Plant Real
variable {V R C : Type} [Fintype V] [DecidableEq V] [Fintype C] {D L : ℕ} [NeZero D]
    (M : System V (Fin D) R) (r : V → ℕ) (F : C → Finset V)
    (μ : Law C) (w : R → ℝ) (q : ℕ → ℝ)

theorem translate (G : Fin L → ℝ) (α n : ℝ)
    (balance : ∀ t : Fin L, ∀ c, G t * (1/2:ℝ)^(F c).card = q t.val * μ.p c) :
    (∑ t : Fin L, G t *
      E (value M (4*α) n F (fun c => (1/2:ℝ)^(F c).card) (t.val+1))) =
    ∑ y, (frame M r F μ w q L α n).ρ y * (frame M r F μ w q L α n).val y := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  rw [E,← mul_div_assoc,mul_sum]
  simp only [div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  simp only [value,Plant.Frame.val,prob,Law.avg,frame,density,mul_sum,sum_mul]
  refine sum_congr rfl fun c _ => ?_
  rw [← mul_assoc,← div_eq_mul_inv (1:ℝ) 2,balance]
  ring

/-- No high-mass adaptive supply with the indicated finite clocks, width,
incidence, and overlap budgets. No witness independence or assumption
about the anchor law, list length, or a successful continuation. -/
theorem rare_success {a K α δ d ε : ℝ} (ha : 0 < a) (hK : 0 < K) (hα : 0 < α)
    (hd : 0 < δ) (hb : 0 < d) (he : 0 < ε) :
    ∃ u η X B H : ℝ, ∃ k : ℕ, 0 < u ∧ u ≤ 1 ∧
      Scales (envelopeK a K α δ u) (gain u α) (discount δ K u)
        (Product.priceBound a (ceiling δ K u)) d ε η X B H k ∧
      ∀ A₁ A₂ : ℝ, 0 < A₁ → ∃ N : ℝ, 0 < N ∧
      ∀ {V R C I : Type} [Fintype V] [DecidableEq V] [Fintype R] [Fintype C]
        [DecidableEq C] [Fintype I] {D L : ℕ} [NeZero D]
        (M : System V (Fin D) R) (b r : V → ℕ) (F : C → Finset V)
        (μ : Law C) (w : R → ℝ) (q : ℕ → ℝ) (n : ℝ)
        (Z : Fin L → ℝ) (J : ℕ) (level : I → Fin J) (f : I → C) (s endTime : I → ℕ)
        (dest : I → Fin L) (P : (V → Fin D) → Prop),
        N ≤ n → RegularGrid M b r F μ w q L a K α n η X H A₁ A₂ →
        (∀ c, ∑ v ∈ F c, (r v:ℝ) ≤ 2*n) →
        (∀ i, s i ≤ L) → (∀ i, endTime i ≤ (dest i).val + 1) →
        (∀ i, -(∑ v ∈ F (f i), delta M (s i) v) ≤ Z (dest i)) →
        (∀ t : Fin L, ∀ c, (J:ℝ)*(6*n/D*exp (Z t))*(1/2:ℝ)^(F c).card = q t.val * μ.p c) →
        Function.Injective (fun i => (f i,dest i,level i)) →
        (∀ x, P x → ∃ i, minAt M (F (f i)) (s i+1) x ∧
          (∑ v ∈ F (f i) \ M.fresh, (r v:ℝ)) ≤ 4*(4*α)*n ∧
          8*(4*α)*n ≤ ∑ v ∈ F (f i), (r v:ℝ) *
            fee M (F (f i)) (endTime i) ((dest i).val+1) x v) →
        (4*α)^2/24 * (pr P - 2 * (rowBudget M / (M.limit+1:ℝ)) / (4*α)) < 2*δ := by
  obtain ⟨u,η,X,B,H,k,hu,hu',hs,h⟩ := grid_obstruction ha hK hα hd hb he
  refine ⟨u,η,X,B,H,k,hu,hu',hs,?_⟩
  intro A₁ A₂ hA₁
  obtain ⟨N,hN,hh⟩ := h A₁ A₂ hA₁
  refine ⟨N,hN,?_⟩
  intro V R C I _ _ _ _ _ _ D L _ M b r F μ w q n Z J level f s endTime dest P hn hg
    hsp hstart hstep htilt hbal hinj hcov
  have hn' := hN.trans_le hn
  have h₁ := simultaneous hg.clock F Z (fun t => t.val+1) f s endTime dest J level P
    hn' (show 0 < 4*α by positivity) hg.centerSize hsp (fun i => ⟨Nat.zero_le _,hstart i⟩)
    hstep (fun t => ⟨Nat.zero_le _,t.isLt,le_trans t.isLt hg.last⟩) htilt hinj hcov
  rw [translate M r F μ w q (fun t => (J:ℝ)*(6*n/D*exp (Z t))) α n hbal] at h₁
  exact h₁.trans_lt (hh _ _ _ n hn hg.valid hg.projected (hg.sampled hn'))

end Barrier.Rows
