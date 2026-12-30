import Barrier.GridDrift

noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Real Restrict
variable {n k U T R : ℕ} [NeZero (size n k)] (S : Board V I)
    (rows : Finset I) (limit : ℕ) {q : Rates} {A η X B g : ℝ} {c : Bool}

theorem unscale (hA : 0 < A) (hn : 0 < n) (hs : Pruned q S A n η X B g)
    {i : I} (hi : S.live c i) :
    (1/2:ℝ)^(S.edge i).card = A*sqrt n*(S.side q.z c).w i := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  simp only [Board.side,bit_pos hi,mul_one,hs.scale.normalization]
  field_simp

theorem row_sum (hA : 0 < A) (hn : 0 < n) (hs : Pruned q S A n η X B g)
    (hr : ∀ i ∈ rows, S.live c i) :
    ∑ i ∈ rows, (1/2:ℝ)^(S.edge i).card ≤ A*sqrt n := by
  have ht : ∑ i ∈ rows, (S.side q.z c).w i ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ rows)
      (fun i _ _ => (S.side q.z c).nn i)).trans (hs.reduced.total_lt c).le
  calc
    _ = A*sqrt n * ∑ i ∈ rows, (S.side q.z c).w i := by
      rw [mul_sum];exact sum_congr rfl fun i hi => unscale S hA hn hs (hr i hi)
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ht

theorem row_price (h : Fits n k U T R) (hA : 0 < A) (hs : Pruned q S A n η X B g)
    (hr : ∀ i ∈ rows, S.live c i) (hg : 0 ≤ g) (hsmall : 2*((U:ℝ)+T)*g ≤ 1)
    (hf : ∀ i ∈ rows, |velocity (speed S.fresh R) (S.edge i)-n| ≤ g*n) :
    rowBudget (run n k U R S rows (span k U T) limit) ≤ A*sqrt n*exp (2*T+1) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (row_sum S rows hA h.pos hs hr) (exp_pos _).le)
  rw [rowBudget,sum_mul]
  apply sum_le_sum
  intro i hi
  have he := close S rows limit h le_rfl hg hsmall (S.edge i) (hf _ hi)
  rw [trend_end h] at he
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
    apply sub_le_iff_le_add'.mp
    exact (abs_le.mp he).2)) (by positivity)

def allowance (n : ℕ) (η α : ℝ) := ⌊η*(α*n)⌋₊
def rowThreshold (A η α p : ℝ) (T : ℕ) :=
  (A*exp (2*T+1)/(α*p*(η*α)))^2

theorem row_budget (h : Fits n k U T R) (hA : 0 < A) (hs : Pruned q S A n η X B g)
    (hr : ∀ i ∈ rows, S.live c i) (hg : 0 ≤ g) (hsmall : 2*((U:ℝ)+T)*g ≤ 1)
    (hf : ∀ i ∈ rows, |velocity (speed S.fresh R) (S.edge i)-n| ≤ g*n)
    {α p : ℝ} (he : 0 < η) (ha : 0 < α) (hp : 0 < p)
    (hb : rowThreshold A η α p T ≤ n) :
    (allowance n η α : ℝ) ≤ η*(α*n) ∧
    rowBudget (run n k U R S rows (span k U T) (allowance n η α)) /
      ((allowance n η α:ℝ)+1) ≤ α*p := by
  have hl := Nat.lt_floor_add_one (η*(α*n))
  have h₁ := (div_le_iff₀ (by positivity : 0 < α*p*(η*α))).mp
    (Real.le_sqrt (by positivity) (by positivity) |>.mpr (show
      (A*exp (2*T+1)/(α*p*(η*α)))^2 ≤ n from hb))
  have h₂ := mul_le_mul_of_nonneg_right h₁ (sqrt_nonneg (n:ℝ))
  refine ⟨Nat.floor_le (by positivity),(div_le_iff₀ (by positivity)).mpr ?_⟩
  refine (row_price S rows _ h hA hs hr hg hsmall hf).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl.le (by positivity : 0 ≤ α*p))
  convert h₂ using 1
  · ring
  rw [show sqrt (n:ℝ)*(α*p*(η*α))*sqrt n = α*p*(η*α)*(sqrt n)^2 by ring,
    sq_sqrt (by positivity)]
  ring

end Barrier.Factory
