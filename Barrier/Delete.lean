import Barrier.Product

noncomputable section
namespace Barrier.Product
open Finset ContactEstimates ErdosAsymptotic.Grid
variable {V R : Type} [Fintype V] [DecidableEq V] [Fintype R]
    (ν : Law R) (E : R → Finset V) (p : V → ℝ) (hp : Safe p)

def price (i : R) := ∑ v ∈ E i, p v

omit [Fintype V] in
theorem coordinate (s : Finset V) (v : V) (i : R) {d : ℝ} (hd : 0 ≤ d) (k : ℕ)
    (hv : v ∈ light ν E d i) :
    rate ν E (insert v s)^k ≤ rate ν E s ^ k + k*d := by
  obtain ⟨h₁,h₂⟩ := unit_interval ν E (insert v s)
  obtain ⟨h₃,h₄⟩ := unit_interval ν E s
  exact power_rise k h₁ h₂ h₃ h₄ hd
    ((rise ν E s v).trans (add_le_add le_rfl (mem_filter.mp hv).2))

theorem per_row {d : ℝ} (hd : 0 ≤ d) (k : ℕ) (i : R) :
    (independent p hp).avg (fun s => unique ν E d s i * rate ν E s^k) ≤
      (independent p hp).avg (fun s =>
        2 * price E p i * (missed E s i * (rate ν E s^k + k*d))) := by
  let ρ := independent p hp
  let F (s : Finset V) := rate ν E s ^ k
  let G (s : Finset V) := F s + k*d
  have hf (s) : 0 ≤ F s := pow_nonneg (unit_interval _ _ _).1 _
  have hg : 0 ≤ ρ.avg (fun s => missed E s i * G s) :=
    ρ.nonneg fun s => mul_nonneg (bit_nn _) (add_nonneg (hf s) (by positivity))
  have hd' (v) (hv : v ∈ light ν E d i) :
      ρ.avg (fun s => bit (s ∩ E i = {v}) * F s) ≤
      2 * p v * ρ.avg (fun s => missed E s i * G s) := by
    have hh := delete_singleton p hp (E i) v (mem_filter.mp hv).1 F G hf
      (fun s _ => coordinate ν E s v i hd k hv)
    rw [sum_filter,sum_filter] at hh
    have eq (P : Prop) [Decidable P] (s : Finset V) (x : ℝ) :
        ρ.p s * (bit P * x) = if P then mass p s * x else 0 := by
      split
      · rw [bit_pos ‹_›,one_mul]; rfl
      · rw [bit_neg ‹_›,zero_mul,mul_zero]
    unfold Law.avg missed
    simp_rw [eq]
    exact hh
  simp only [unique,sum_mul]
  rw [Law.sum _ (light ν E d i) (fun s v => bit (s ∩ E i = {v}) * F s),Law.mul]
  refine (sum_le_sum hd').trans ?_
  rw [← sum_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => (hp _).1))
    (by norm_num)) hg

theorem delete {d : ℝ} (hd : 0 ≤ d) (k : ℕ) :
    (independent p hp).avg (statistic ν E d k) ≤
      (independent p hp).avg (fun s => ν.avg (fun i =>
        2 * price E p i * (missed E s i * (rate ν E s^k + k*d)))) := by
  have h := ν.mono (per_row ν E p hp hd k)
  rw [Law.commute _ (independent p hp),Law.commute _ (independent p hp)] at h
  simp only [Law.mul' ν] at h
  exact h

theorem decay {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (k : ℕ) :
    (1-x)*(x^k)^2 ≤ 1/((k:ℝ)+1) := by
  have h : (1+(k:ℝ)*(1-x))*x^k ≤ 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,pow_succ,mul_comm (x^k),← mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx _)) ih
      have hz := mul_nonneg (show 0 ≤ (k:ℝ)+1 by positivity) (sq_nonneg (1-x))
      linarith
  rw [le_div_iff₀ (by positivity)]
  have h₀ : (x^k)^2 ≤ x^k :=
    (sq _).trans_le (mul_le_of_le_one_right (pow_nonneg hx _) (pow_le_one₀ hx hx'))
  calc
    _ = (((k:ℝ)+1)*(1-x)) * (x^k)^2 := by ring
    _ ≤ (1+(k:ℝ)*(1-x))*x^k := mul_le_mul (by linarith) h₀ (sq_nonneg _)
      (add_nonneg zero_le_one (mul_nonneg (by positivity) (by linarith)))
    _ ≤ _ := h

theorem young {b x r d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (P : Prop) :
    2*x*(bit P*(r+d)) ≤ (b+d)*x^2 + (bit P*(r^2)/b + d) := by
  have h : 2*x*(bit P*r) ≤ b*x^2 + bit P*r^2/b := by
    have he : bit P ^ 2 = bit P := by unfold bit; split <;> norm_num
    have h := sq_nonneg (b*x - bit P*r)
    rw [sub_sq,mul_pow (bit P),he] at h
    field_simp
    linarith
  have h' : 2*x*bit P ≤ x^2+1 := by unfold bit; split <;> nlinarith [sq_nonneg (x-1)]
  linarith [mul_le_mul_of_nonneg_right h' hd]

end Barrier.Product
