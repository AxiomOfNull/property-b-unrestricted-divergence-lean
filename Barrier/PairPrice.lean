import Barrier.ManyPairs

noncomputable section
namespace Barrier.ShortCut
open Finset ErdosAsymptotic.Grid Real Plant
open scoped Classical
variable {V I C : Type} [DecidableEq V] [Fintype V] [Fintype C]

variable (T : Finset I) (E : I → Finset V) (r : V → ℝ) (S : Finset V)
    {a B n p : ℝ}
def factor (a B : ℝ) := max 4 (64*B/a^2)
theorem factor_nn (a B : ℝ) : 0 ≤ factor a B := le_trans (by norm_num) (le_max_left _ _)


theorem pair_price (hn : 0 < n) (ha : 0 < a) (hb : 0 ≤ B)
    (hr : ∀ v, 1 ≤ r v) (hs : ∀ i ∈ T, ((E i).card:ℝ) ≤ n)
    (hne : (ready T E S).Nonempty)
    (hf : 1/8 ≤ expenses T E r S (n^2)) (h₁ : p ≤ 1)
    (hp : p*((a*n)^2/2) ≤ ((spanSet T E S).card:ℝ)^2 * (B/n^2)) :
    p*n^2 ≤ factor a B * expenses T E r S (n^2) := by
  let W := ((spanSet T E S).card:ℝ)
  let D := expenses T E r S (n^2)
  have hd : 0 ≤ D := le_trans (by norm_num) hf
  have hw : 0 ≤ W := Nat.cast_nonneg _
  by_cases h : n+1*n^2 ≤ W
  · have hc := paid_large T E r S hr hn zero_le_one le_rfl hs h hne
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hd)
    linarith only [hc,mul_le_mul_of_nonneg_right h₁ (sq_nonneg n)]
  have hbound : W^2 ≤ 32*n^2*D := by
    by_cases hh : W ≤ 2*n
    · nlinarith only [pow_le_pow_left₀ hw hh 2,mul_le_mul_of_nonneg_left hf (sq_nonneg n)]
    let u := (W-n)/n^2
    have hu : 0 ≤ u := div_nonneg (by linarith) (sq_nonneg n)
    have hu' : u ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have he : u*n^2 = W-n := div_mul_cancel₀ _ (by positivity)
    have hc : n^2*(u/2)^2 ≤ D := paid_large T E r S hr hn hu hu' hs (by
      change n+u*n^2 ≤ W;rw [he];linarith) hne
    have h₀ : W ≤ 2*(u*n^2) := by linarith only [hh,he]
    linarith only [pow_le_pow_left₀ hw h₀ 2,mul_le_mul_of_nonneg_left hc (sq_nonneg n),
      mul_nonneg (sq_nonneg n) hd]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hd)
  have hstep : p*((a*n)^2/2) ≤ 32*B*D :=
    (hp.trans (mul_le_mul_of_nonneg_right hbound (by positivity))).trans_eq (by field_simp)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < a^2)]
  linarith only [hstep]

end Barrier.ShortCut
