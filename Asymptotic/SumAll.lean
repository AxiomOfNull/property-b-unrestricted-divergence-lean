module
public import Asymptotic.PhaseSum
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section
namespace ErdosAsymptotic.Colour
open Finset Trial Grid Late Prefix Real

/-- For j > 10 the tilted case gains a factor exp (-j/10) and the other case
has stronger decay. The constant exp 50 also covers the untilted level 10. -/
private theorem decay {j : ℕ} (hj : 10 ≤ j) (I : Bool) :
    exp (rate j I * j) * exp (2*offset j I + 1) *
      exp (30-2*((j:ℝ)+1)-2*height j I) ≤ exp 50 * exp (-1/10)^j := by
  have hj' : 10 ≤ (j:ℝ) := by exact_mod_cast hj
  have h : exp (1/25) ≤ 17/16 := by
    rw [← neg_neg (1/25 : ℝ), exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [add_one_le_exp (-(1/25))]
  have ht : exp (1/25-2/5) ≤ 3/4 := by
    rw [← neg_neg (1/25-2/5 : ℝ), exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [add_one_le_exp (-(1/25-2/5))]
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ (j:ℝ)-1 by linarith)
  have hn := mul_le_mul_of_nonneg_left ht (show 0 ≤ (j:ℝ)-1 by linarith)
  rw [← exp_natCast_mul, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  cases I
  · simp [height,offset,rate]
    linarith
  by_cases he : j = 10
  · simp [height,offset,rate,he]
    linarith
  · simp [height,offset,rate,he]
    linarith

/-- The logarithm costs at most 4(j+1)+1 and the shift is (2j+1)N/k. -/
private theorem area {k j N step : ℕ} (hk : 2 ≤ k) (hj : 10 ≤ j) (hn : N = k*step) :
    8*(k:ℝ)*((j*step+j*step+step : ℕ):ℝ)*(log (k+threshold k j) - log k) +
      16*((j:ℝ)+4*(12*j))*N + 96*(1+2*(12*(j:ℝ))^2)*N ≤
      30000*(j:ℝ)^2*N := by
  have hK : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hJ : 10 ≤ (j:ℝ) := by exact_mod_cast hj
  have hlog : log (k+threshold k j) - log k ≤ 4*((j:ℝ)+1)+1 := by
    let t := 4*((j:ℝ)+1)
    have he : 1 ≤ exp t := one_le_exp_iff.mpr (by unfold t; positivity)
    have hu : (k:ℝ)+threshold k j ≤ k*exp (t+1) := by
      rw [exp_add]
      unfold threshold
      change (k:ℝ)+k*exp t ≤ k*(exp t * exp 1)
      have hl : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
      nlinarith [mul_le_mul_of_nonneg_left
        (show 1 + exp t ≤ exp t * exp 1 by nlinarith) hK.le]
    have hh := log_le_log (by unfold threshold; positivity) hu
    rw [log_mul hK.ne' (exp_pos _).ne', log_exp] at hh
    exact (sub_le_iff_le_add').mpr hh
  refine le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hlog
    (by positivity)) le_rfl) le_rfl) ?_
  have hp : 8*((j:ℝ)+j+1)*(4*(j+1)+1) + 16*(j+4*(12*j)) +
      96*(1+2*(12*(j:ℝ))^2) ≤ 30000*(j:ℝ)^2 := by
    nlinarith
  rw [hn]
  push_cast
  convert mul_le_mul_of_nonneg_right hp (show 0 ≤ (k:ℝ)*step by positivity) using 1
  ring

private def majorant (j : ℕ) := (j:ℝ)^3 * exp (-1/10)^j

private def scaleCost : ℝ := (8 * 4800^3) * (momentCost * 4 * 30000 * 25 * exp 50)

/-- The factor N from the grid bound cancels the inverse palette size in the envelope. -/
private theorem collect {k N m M j : ℕ} (hk : 2 ≤ k) (hN : 0 < N)
    (hj : 10 ≤ j) (hm : m ≤ M) (I : Bool) {w : ℝ}
    (hw : w ≤ 30000*(j:ℝ)^2*N) :
    (8 * 4800^3) * (m * envelope N k j I * factor j I / (k:ℝ)^2 * w) ≤
      scaleCost * (M:ℝ) * (1/4:ℝ)^k / k * majorant j := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hc : 0 ≤ momentCost := by unfold momentCost; positivity
  have he : 0 ≤ envelope N k j I := by unfold envelope; positivity
  have hf : 0 ≤ factor j I := by unfold factor; positivity
  have hm' : (m:ℝ) ≤ M := by exact_mod_cast hm
  have hp : (1/4:ℝ)^(k-1) = 4 * (1/4:ℝ)^k := by
    conv => rhs; rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), pow_succ]
    ring
  have hj' : 1+24*(j:ℝ) ≤ 25*(j:ℝ) := by
    linarith [show 10 ≤ (j:ℝ) by exact_mod_cast hj]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hw (by positivity)) (by norm_num)) ?_
  unfold envelope factor majorant scaleCost
  rw [hp]
  calc
    _ = (8 * 4800^3) * (momentCost * 4 * 30000) * m * (1/4:ℝ)^k / k *
        (j:ℝ)^2 * (1+24*(j:ℝ)) *
        (exp (rate j I * j) * exp (2*offset j I + 1) *
          exp (30-2*((j:ℝ)+1)-2*height j I)) := by
            field_simp
    _ ≤ (8 * 4800^3) * (momentCost * 4 * 30000) * M * (1/4:ℝ)^k / k *
        (j:ℝ)^2 * (25*(j:ℝ)) * (exp 50 * exp (-1/10)^j) := by
          have hd := decay hj I
          gcongr
    _ = _ := by ring

/-- The cubic times geometric majorant is summable independently of the
number of levels. Each pair of edges costs at most a constant times 4⁻ᵏ/k. -/
theorem sum_all : ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
    {H : Finset (Finset V)} {k N step J a b : ℕ},
    Uniform k H → 2 ≤ k → 10 ≤ J → J ≤ k → N = k*step → 0 < step →
    (N:ℝ)/4 ≤ (a:ℝ)-J*step → 2*(Fintype.card V:ℝ) ≤ (a:ℝ) →
    a ≤ b → b+J*step+step < N →
    (∀ j : ℕ, 10 ≤ j → j ≤ J → (b:ℝ)+j*step+step ≤ N*(1/2+1/(j:ℝ))) →
    (∑ B ∈ H, ∑ j ∈ Icc 10 J, ∑ I : Bool, ∑ i ∈ range (b - 20*J*step - a),
      E (fun r : V → Fin N => bit (phase H B (a+i+1) j step I r))) ≤
      C * (H.card:ℝ)^2 * (1/4:ℝ)^k / k := by
  have hsumm : Summable majorant := summable_pow_mul_geometric_of_norm_lt_one 3
    (r := exp (-1/10)) (by rw [Real.norm_of_nonneg (exp_pos _).le,exp_lt_one_iff]; norm_num)
  have hm (j : ℕ) : 0 ≤ majorant j := by unfold majorant; positivity
  have hM : 0 ≤ ∑' j, majorant j := tsum_nonneg hm
  have hc : 0 ≤ scaleCost := by unfold scaleCost momentCost; positivity
  refine ⟨2 * scaleCost * (∑' j, majorant j), by positivity, ?_⟩
  intro V _ _ H k N step J a b hu hk _ hJk hn hs hlo hv hab hw hwin
  let D := scaleCost * (H.card:ℝ) * (1/4:ℝ)^k / k
  have hD : 0 ≤ D := by unfold D; positivity
  calc
    _ ≤ ∑ _B ∈ H, ∑ j ∈ Icc 10 J, ∑ _I : Bool, D * majorant j := by
      refine sum_le_sum fun B hB => sum_le_sum fun j hj => sum_le_sum fun I _ => ?_
      obtain ⟨hl,hr⟩ := mem_Icc.mp hj
      have hj := Nat.mul_le_mul_right step hr
      have hjs : (j:ℝ)*step ≤ (J:ℝ)*step := by exact_mod_cast hj
      have hi : (a:ℝ) + ((b-20*J*step-a:ℕ):ℝ) ≤ b := by
        exact_mod_cast (show a+(b-20*J*step-a) ≤ b by omega)
      have hv' : 2*((univ : Finset (Outside B)).card:ℝ) ≤ (a:ℝ)+j*step+step := by
        have hcard : ((univ : Finset (Outside B)).card:ℝ) ≤ Fintype.card V := by
          rw [card_univ]
          exact_mod_cast Fintype.card_subtype_le (fun x => x ∉ B)
        linarith [show 0 ≤ (j:ℝ)*step by positivity, Nat.cast_nonneg (α := ℝ) step]
      refine (phase_sum (a := a) hu hk (hu B hB) (by omega : 1 ≤ j) (hr.trans hJk) hn hs
        (b-20*J*step-a) (by linarith) hv' (by omega) (by linarith [hwin j hl hr]) I).trans ?_
      exact collect (m := (partners H B).card) hk (by omega : 0 < N) hl (card_filter_le _ _) I (area hk hl hn)
    _ = (H.card:ℝ) * (2 * D) * ∑ j ∈ Icc 10 J, majorant j := by
      simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat,
        ← mul_sum]
      ring
    _ ≤ (H.card:ℝ) * (2 * D) * ∑' j, majorant j :=
      mul_le_mul_of_nonneg_left (hsumm.sum_le_tsum _ (fun j _ => hm j)) (by positivity)
    _ = _ := by unfold D; ring

end ErdosAsymptotic.Colour
