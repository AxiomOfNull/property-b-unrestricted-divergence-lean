import Barrier.Fluctuation

noncomputable section
namespace Barrier.Sign
open Finset ErdosAsymptotic.Grid Real
open scoped Classical
variable {V I X : Type} [Fintype V] [DecidableEq V] [Fintype X]

variable {r : I → V → ℝ} {s : Screen I X (kernel r univ)} {z : X → V → Bool}

def shift (b h : V → ℝ) (a : V → Bool) := ∑ v, drift (b v) (h v) (a v)

def factor (b h : V → ℝ) (δ : ℝ) (a : V → Bool) := exp (δ * |shift b h a|)

theorem Full.exponential (hc : Full r s z) (i : I) (h : V → ℝ) {t : ℝ}
    (ht : |t| ≤ 1/100) (hh : ∀ v, |h v| ≤ 1) (hr : ∀ v, |r i v| ≤ 49/50) :
    (s.p i).avg (fun x => exp (t * shift (r i) h (z x))) ≤
      exp (100*t^2*∑ v, (r i v)^2) := by
  simp only [shift,mul_sum,exp_sum]
  rw [hc.moment i (fun v a => exp (t*drift (r i v) (h v) a))]
  refine prod_le_prod₀ ?_ (fun v _ => mgf ht (hh v) (hr v))
  intro v _
  refine E_nn fun a => mul_nonneg ?_ (exp_pos _).le
  have h₁ := abs_le.mp (hr v)
  cases a <;> simp [sign] <;> linarith

theorem Full.second (hc : Full r s z) (i : I) (h : V → ℝ) {δ : ℝ}
    (ht : |δ| ≤ 1/200) (hh : ∀ v, |h v| ≤ 1) (hr : ∀ v, |r i v| ≤ 49/50) :
    (s.p i).avg (fun x => (factor (r i) h δ (z x))^2) ≤
      2*exp (400*δ^2*∑ v, (r i v)^2) := by
  have hp : |2*δ| ≤ 1/100 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith
  have hn : |-(2*δ)| ≤ 1/100 := by rw [abs_neg];exact hp
  have h₁ := hc.exponential i h hp hh hr
  have h₂ := hc.exponential i h hn hh hr
  have he := add_le_add h₁ h₂
  rw [← Law.add] at he
  refine le_trans ((s.p i).mono ?_) (he.trans_eq ?_)
  · intro x
    simp only [factor,sq,← exp_add]
    rcases le_total 0 (shift (r i) h (z x)) with ha|ha
    · rw [abs_of_nonneg ha,← two_mul,← mul_assoc]
      exact le_add_of_nonneg_right (exp_pos _).le
    rw [abs_of_nonpos ha,← two_mul,← mul_assoc,mul_neg,← neg_mul]
    exact le_add_of_nonneg_left (exp_pos _).le
  rw [neg_sq,← two_mul,show 100*(2*δ)^2 = 400*δ^2 by ring]

theorem Full.screened (hc : Full r s z) (i : I) (h : V → ℝ) {δ : ℝ}
    (ht : |δ| ≤ 1/200) (hh : ∀ v, |h v| ≤ 1) (hr : ∀ v, |r i v| ≤ 49/50)
    (P : X → Prop) :
    s.μ.avg (fun x => s.L i x * factor (r i) h δ (z x) * bit (P x)) ^ 2 ≤
      (2*exp (400*δ^2*∑ v, (r i v)^2)) * (s.p i).avg (fun x => bit (P x)) := by
  have he : s.μ.avg (fun x => s.L i x * factor (r i) h δ (z x) * bit (P x)) =
      (s.p i).avg (fun x => factor (r i) h δ (z x) * bit (P x)) := by
    simp only [Law.avg,s.density,mul_assoc]
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hc.second i h ht hh hr)
    ((s.p i).nonneg fun x => bit_nn (P x)))
  apply Law.cs _ _ _ _ (fun _ => sq_nonneg _) (fun _ => bit_nn _)
  intro x; by_cases hx : P x <;> simp [bit,hx]

end Barrier.Sign
