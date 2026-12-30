import Barrier.Success

noncomputable section
namespace Barrier.Rows
open Finset ErdosAsymptotic.Grid Plant Real

def tolerance (α p : ℝ) := (4*α)^2*p/96

theorem cutoff {α p prob cost : ℝ} (ha : 0 < α) (h : p ≤ prob) (hc : cost ≤ α*p) :
    2*tolerance α p ≤ (4*α)^2/24*(prob - 2*cost/(4*α)) := by
  have h' : 2*cost/(4*α) ≤ p/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  calc
    _ = (4*α)^2/24 * (p - p/2) := by unfold tolerance; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem no_supply {a K α p d ε : ℝ} (ha : 0 < a) (hK : 0 < K) (hα : 0 < α)
    (hp : 0 < p) (hb : 0 < d) (he : 0 < ε) :
    ∃ u η X B H : ℝ, ∃ k : ℕ, 0 < u ∧ u ≤ 1 ∧
      Scales (envelopeK a K α (tolerance α p) u) (gain u α) (discount (tolerance α p) K u)
        (Product.priceBound a (ceiling (tolerance α p) K u)) d ε η X B H k ∧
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
        rowBudget M / (M.limit+1:ℝ) ≤ α*p → pr P < p := by
  have hd : 0 < tolerance α p := by unfold tolerance; positivity
  obtain ⟨u,η,X,B,H,k,hu,hu',hs,h⟩ := rare_success ha hK hα hd hb he
  refine ⟨u,η,X,B,H,k,hu,hu',hs,?_⟩
  intro A₁ A₂ hA₁
  obtain ⟨N,hN,hh⟩ := h A₁ A₂ hA₁
  refine ⟨N,hN,?_⟩
  intro V R C I _ _ _ _ _ _ D L _ M b r F μ w q n Z J level f s endTime dest P hn hg
    hsp hstart hstep htilt hbal hinj hcov hc
  exact lt_of_not_ge fun hp' => (hh M b r F μ w q n Z J level f s endTime dest P hn hg
    hsp hstart hstep htilt hbal hinj hcov).not_ge (cutoff hα hp' hc)

end Barrier.Rows
