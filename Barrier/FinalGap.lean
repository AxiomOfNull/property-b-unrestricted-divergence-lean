import Barrier.ProductBound
import Barrier.Scales

noncomputable section
namespace Barrier.Product
open Finset ErdosAsymptotic.Grid Real
variable {V R X Y : Type} [Fintype V] [DecidableEq V] [Fintype R] [Fintype X] [Fintype Y]
    (π₀ : Law Y) (ν : Y → Law R) (E : Y → R → Finset V)

def testValue (d : ℝ) (k : ℕ) (τ : Law (Finset V)) :=
  π₀.avg (fun y => τ.avg (statistic (ν y) (E y) d k))
def moment2 (τ : Law (Finset V)) :=
  π₀.avg (fun y => τ.avg (second (ν y) (E y)))

omit [Fintype V] in
theorem score_bounds (ν : Law R) (E : R → Finset V) (d : ℝ) (s : Finset V) :
    0 ≤ score ν E d s ∧ score ν E d s ≤ 1 := by
  refine ⟨ν.nonneg fun _ => sum_nonneg fun _ _ => bit_nn _,
    (ν.mono (g := fun _ => 1) ?_).trans_eq (ν.const _)⟩
  intro i
  unfold unique
  by_cases h : ∃ v ∈ light ν E d i, s ∩ E i = {v}
  · obtain ⟨v,hv,he⟩ := h
    rw [sum_eq_single_of_mem v hv,bit_pos he]
    intro w _ hw
    exact bit_neg fun hh => hw (singleton_inj.mp (hh.symm.trans he))
  · rw [sum_eq_zero (fun v hv => bit_neg (fun hh => h ⟨v,hv,hh⟩))]
    exact zero_le_one

theorem lower19 (τ : Law (Finset V)) (d : ℝ) (k : ℕ)
    (P : Y → Finset V → Prop) {c e : ℝ}
    (hi : c ≤ π₀.avg (fun y => τ.avg (fun s => bit (P y s)*score (ν y) (E y) d s)))
    (hz : π₀.avg (fun y => τ.avg (fun s =>
        bit (P y s)*(1-rate (ν y) (E y) s))) ≤ e) :
    c - k*e ≤ testValue π₀ ν E d k τ := by
  have h (y s) : bit (P y s)*score (ν y) (E y) d s -
      k*(bit (P y s)*(1-rate (ν y) (E y) s)) ≤ statistic (ν y) (E y) d k s := by
    obtain ⟨hr,hr'⟩ := unit_interval (ν y) (E y) s
    obtain ⟨hh,hh'⟩ := score_bounds (ν y) (E y) d s
    unfold statistic
    by_cases h : P y s
    · rw [bit_pos h,one_mul,one_mul]
      have hp := power_rise k (x := 1) zero_le_one le_rfl hr hr' (sub_nonneg.mpr hr') (by linarith)
      rw [one_pow] at hp
      nlinarith only [hp,mul_le_mul_of_nonneg_right hh'
        (sub_nonneg.mpr (pow_le_one₀ hr hr' (n := k)))]
    · rw [bit_neg h,zero_mul,zero_mul,mul_zero,sub_zero]; positivity
  have hh := π₀.mono fun y => τ.mono (h y)
  simp only [Law.sub,Law.mul] at hh
  exact (sub_le_sub hi (mul_le_mul_of_nonneg_left hz (by positivity))).trans hh

/-- A separation theorem for the statistic (19). When the good-list
bounds hold, every eligible product mixture with bounded second moment
must change that statistic by more than the displayed error tolerance. -/
theorem separation (τ : Law (Finset V)) (P : Y → Finset V → Prop)
    (μ : Law X) (p : X → V → ℝ) (hp : ∀ x, Safe (p x))
    {K c A B b ε η D F H h d e t : ℝ} {k : ℕ} (hs : Scales K c A B b ε η D F H k)
    (hh : 0 < h) (hu : h ≤ H) (hd : 0 ≤ d)
    (hi : c/h ≤ π₀.avg (fun y => τ.avg (fun s => bit (P y s)*score (ν y) (E y) d s)))
    (hz : π₀.avg (fun y => τ.avg (fun s =>
        bit (P y s)*(1-rate (ν y) (E y) s))) ≤ A*η + e)
    (hm : moment2 π₀ ν E (mixture μ p hp) + 1 ≤ B)
    (ht : k*e + k*d*B + t ≤ c/(2*H)) :
    testValue π₀ ν E d k (mixture μ p hp) + t < testValue π₀ ν E d k τ := by
  have hl := lower19 π₀ ν E τ d k P hi hz
  have hpen : 0 ≤ penalty k d := by unfold penalty; positivity
  have hv : testValue π₀ ν E d k (mixture μ p hp) ≤ penalty k d * B :=
    (mixed_bound μ p hp π₀ ν E hd k).trans (mul_le_mul_of_nonneg_left hm hpen)
  have hg := hs.gap h hh hu
  unfold penalty at hv
  simp only [div_eq_mul_inv] at hv hg hl ht
  linarith only [hl,hv,hg,ht]

end Barrier.Product
