import Barrier.ContactPlan

noncomputable section
namespace Barrier.Rows
open Finset ErdosAsymptotic.Grid
open scoped Classical
variable {V R ι : Type} [Fintype V] [DecidableEq V] {D : ℕ} [NeZero D]
    (M : System V (Fin D) R) (F : Finset V)

open Triples Plant
variable {r b : V → ℕ} {n Q H e : ℝ} {L : ℕ} {hn : 0 < velocity r F}

open Clock
structure Band (b r : V → ℕ) (L : ℕ) : Prop where
  rule : ∀ v, M.time v = tick (b v) (r v)
  speed : ∀ v, 0 < r v
  lower : ∀ v, D ≤ 100*b v
  upper : ∀ v, 100*(b v + r v*L) ≤ 99*D

variable {M}
theorem Window.band (h : Window M b r 0 L) : Band M b r L :=
  ⟨h.rule,h.speed,fun v => by have := h.lower v; simp only [Nat.mul_zero] at this;omega,
     fun v => by have := h.upper v;omega⟩

theorem Band.margin (h : Band M b r L) {t : ℕ} (hh : t ≤ L) (v : V) :
    1/100 ≤ pr (fun u => M.time v u ≤ t) ∧ pr (fun u => M.time v u ≤ t) ≤ 99/100 := by
  have hl' : D ≤ 100*(b v + r v*t) := (h.lower v).trans (by gcongr;omega)
  have hh' : 100*(b v + r v*t) ≤ 99*D := le_trans (by gcongr) (h.upper v)
  have hd : (0:ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  simp only [h.rule,cdf (h.speed v),min_eq_left (by omega : b v + r v*t ≤ D)]
  constructor
  · rw [div_le_div_iff₀ (by norm_num) hd,one_mul,mul_comm]
    exact_mod_cast hl'
  · rw [div_le_div_iff₀ hd (by norm_num),mul_comm]
    exact_mod_cast hh'

theorem Band.atom (h : Band M b r L) {t : ℕ} (hh : t ≤ L) (v : V) :
    pr (fun u => M.time v u = t+1) ≤ (r v : ℝ)/D := by
  have hh' : 100*(b v + r v*t) ≤ 99*D := le_trans (by gcongr) (h.upper v)
  have he : (fun u => M.time v u = t+1) = @segment D (b v) (r v) t 1 := by
    ext u
    simp only [Clock.segment,h.rule]
    omega
  rw [he,Clock.mass (h.speed v) (by omega),mul_one]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) (by positivity)

theorem Band.mesh (h : Band M b r L) (hd : 200 * (∑ v, (r v:ℝ)) ≤ D) :
    Mesh M.time (fun v => (r v:ℝ)/D) L := by
  intro t ht
  have hD : (0:ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  constructor
  · intro v
    have hh : 100 * (b v + r v*(t+1)) ≤ 99*D := le_trans (by gcongr; omega) (h.upper v)
    have he : arrives M.time t v = @segment D (b v) (r v) t 1 := by
      ext u
      simp only [Clock.segment,h.rule,arrives]
      omega
    rw [Nat.mul_add (r v),mul_one] at hh
    rw [he,Clock.mass (h.speed v) (by omega),mul_one,min_eq_left (by omega)]
  · refine le_trans (b:=∑ v, 100*((r v:ℝ)/D)) (sum_le_sum fun v _ => ?_) ?_
    · have hm := (h.margin ht v).1
      refine (div_le_iff₀ (by linarith)).mpr ?_
      have hp : 0 ≤ (r v:ℝ)/D := by positivity
      linarith only [mul_le_mul_of_nonneg_left hm hp]
    simp_rw [div_eq_mul_inv (r _ : ℝ)]
    rw [← mul_sum,← sum_mul,← div_eq_mul_inv,← mul_div_assoc,div_le_iff₀ hD]
    linarith

end Barrier.Rows
