import Barrier.Delete
import Mathlib.Analysis.Real.Sqrt

noncomputable section
namespace Barrier.Product
open Finset ErdosAsymptotic.Grid Real
variable {V R X Y : Type} [Fintype V] [DecidableEq V] [Fintype R] [Fintype X] [Fintype Y]
    (ν : Law R) (E : R → Finset V) (p : V → ℝ) (hp : Safe p)

omit [Fintype R] in
theorem price_sq (i : R) :
    price E p i ^ 2 ≤ (independent p hp).avg (fun s => ((s ∩ E i).card:ℝ)^2) := by
  let ρ := independent p hp
  have he : price E p i = ρ.avg (fun s => ((s ∩ E i).card:ℝ)) := by
    have hx (s : Finset V) : (↑(s ∩ E i).card:ℝ) = ∑ v ∈ E i, bit ({v} ⊆ s) := by
      have h (v : V) : bit ({v} ⊆ s) = if v ∈ s then (1:ℝ) else 0 := by
        split
        · exact bit_pos (singleton_subset_iff.mpr ‹_›)
        · exact bit_neg fun hh => ‹v ∉ s› (singleton_subset_iff.mp hh)
      simp_rw [h]
      rw [← sum_filter,show (E i).filter (fun v => v ∈ s) = s ∩ E i by ext; simp [and_comm]]
      simp
    simp_rw [hx]
    rw [Law.sum ρ (E i) (fun s v => bit ({v} ⊆ s))]
    exact sum_congr rfl fun v _ => by simpa using (moment p hp {v}).symm
  rw [he]
  exact ρ.sq_avg _

def second (s : Finset V) := ν.avg fun i => ((s ∩ E i).card:ℝ)^2
def penalty (k : ℕ) (d : ℝ) := 1 / sqrt ((k:ℝ)+1) + k*d

theorem product_bound {d : ℝ} (hd : 0 ≤ d) (k : ℕ) :
    (independent p hp).avg (statistic ν E d k) ≤
    penalty k d * ((independent p hp).avg (second ν E) + 1) := by
  let b := 1 / sqrt ((k:ℝ)+1)
  have hb : 0 < b := by unfold b; positivity
  have hpen : 0 < penalty k d := by unfold penalty; positivity
  have h (s : Finset V) : ν.avg (fun i =>
        2 * price E p i * (missed E s i * (rate ν E s^k + k*d))) ≤
      penalty k d * (ν.avg (fun i => price E p i^2) + 1) := by
    have hh := ν.mono (fun i => young (x := price E p i) (r := rate ν E s ^ k)
      hb (by positivity : 0 ≤ k*d) (Disjoint s (E i)))
    simp only [Law.add,Law.mul,div_eq_mul_inv,Law.mul',Law.const] at hh
    refine hh.trans ?_
    have h₀ := unit_interval ν E s
    have h₁ : ν.avg (missed E s) * (rate ν E s^k)^2 ≤ b^2 := by
      convert decay h₀.1 h₀.2 k using 1
      · unfold rate; ring
      · unfold b; rw [div_pow,one_pow,Real.sq_sqrt (by positivity)]
    have h₂ := mul_le_mul_of_nonneg_right h₁ (inv_nonneg.mpr hb.le)
    rw [sq b,mul_assoc b b,mul_inv_cancel₀ hb.ne',mul_one] at h₂
    change _ ≤ (b+(k:ℝ)*d) * _
    unfold missed at h₂
    linarith
  refine (delete ν E p hp hd k).trans ((Law.mono _ h).trans ?_)
  rw [Law.const]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hpen.le
  unfold second
  rw [Law.commute (independent p hp) ν]
  exact ν.mono (price_sq E p hp)

def mixture (μ : Law X) (p : X → V → ℝ) (hp : ∀ x, Safe (p x)) :=
  μ.marginal fun x => independent (p x) (hp x)

theorem mixed_bound (μ : Law X) (p : X → V → ℝ) (hp : ∀ x, Safe (p x))
    (π₀ : Law Y) (ν : Y → Law R) (E : Y → R → Finset V) {d : ℝ} (hd : 0 ≤ d) (k : ℕ) :
    π₀.avg (fun y => (mixture μ p hp).avg (statistic (ν y) (E y) d k)) ≤
    penalty k d * (π₀.avg (fun y => (mixture μ p hp).avg (second (ν y) (E y))) + 1) := by
  have hb (y : Y) := μ.mono fun x => product_bound (ν y) (E y) (p x) (hp x) hd k
  have h := π₀.mono hb
  simp only [Law.mul,Law.add,Law.const] at h
  simpa only [mixture,Law.marginal_avg] using h

end Barrier.Product
