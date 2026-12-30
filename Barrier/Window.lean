import Barrier.Opportunity

noncomputable section
namespace Barrier.Rows
open Finset ErdosAsymptotic.Grid Clock

variable {V R : Type*} [Fintype V] [DecidableEq V] {D : ℕ} [NeZero D]
    (M : System V (Fin D) R)
structure Window (b r : V → ℕ) (lo hi : ℕ) : Prop where
  rule : ∀ v, M.time v = tick (b v) (r v)
  speed : ∀ v, 0 < r v
  fresh : ∀ v ∈ M.fresh, r v = 1
  lower : ∀ v, D ≤ 3 * (b v + r v*lo)
  upper : ∀ v, 3 * (b v + r v*hi) ≤ 2 * D

variable {M} {b r : V → ℕ} {lo hi : ℕ}

omit [Fintype V] [DecidableEq V] in
theorem Window.margin (h : Window M b r lo hi) {t : ℕ} (hl : lo ≤ t) (hh : t ≤ hi) (v : V) :
    1/3 ≤ pr (fun u => M.time v u ≤ t) ∧ pr (fun u => M.time v u ≤ t) ≤ 2/3 := by
  have hl' : D ≤ 3*(b v + r v*t) := (h.lower v).trans (by gcongr)
  have hh' : 3 * (b v + r v*t) ≤ 2*D := le_trans (by gcongr) (h.upper v)
  have hd : (0:ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  simp only [h.rule,cdf (h.speed v),min_eq_left (by omega : b v + r v*t ≤ D)]
  constructor
  · rw [div_le_div_iff₀ (by norm_num) hd,one_mul,mul_comm]
    exact_mod_cast hl'
  · rw [div_le_div_iff₀ hd (by norm_num),mul_comm]
    exact_mod_cast hh'

omit [Fintype V] [DecidableEq V] [NeZero D] in
theorem Window.atom (h : Window M b r lo hi) {t : ℕ} (hh : t ≤ hi) (v : V) :
    pr (fun u => M.time v u = t+1) ≤ (r v : ℝ)/D := by
  have hh' : 3 * (b v + r v*t) ≤ 2*D := le_trans (by gcongr) (h.upper v)
  have he : (fun u => M.time v u = t+1) = @segment D (b v) (r v) t 1 := by
    ext u
    simp only [Clock.segment,h.rule]
    omega
  rw [he,mass (h.speed v) (by omega),mul_one]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) (by positivity)

theorem Window.minimum (h : Window M b r lo hi) (F : Finset V) {t : ℕ} (hl : lo ≤ t)
    (hh : t ≤ hi) {n B : ℝ} (hs : ∑ v ∈ F, (r v:ℝ) ≤ 2*n)
    (hb : -(∑ v ∈ F, delta M t v) ≤ B) :
    pr (minAt M F (t+1)) ≤ (6*n/D*Real.exp B) * (1/2:ℝ)^F.card := by
  refine (min_cost M F t (fun v => (r v:ℝ)/D) (fun v _ => by positivity)
    (fun v _ => h.atom hh v) (fun v _ => (h.margin hl hh v).2)).trans ?_
  simp only [div_eq_mul_inv,← sum_mul]
  have hn : 0 ≤ n := by linarith [show 0 ≤ ∑ v ∈ F, (r v:ℝ) by positivity]
  rw [mul_assoc (6*n*(D:ℝ)⁻¹),mul_comm (Real.exp B),← mul_assoc (3:ℝ)]
  gcongr ?_ * _ * (_ * Real.exp ?_)
  linarith

end Barrier.Rows
