import Barrier.TiltWindow

noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Real Arena
variable {n k U T R : ℕ} [NeZero (size n k)] {F E : Finset V} {r : V → ℕ}
    {s j j₀ lo hi t : ℕ} {g : ℝ}



def levelPrice (n j₀ : ℕ) (F E : Finset V) :=
  (wide j₀)^3 * (403*n) * overhead *
    (2*((1/2:ℝ)^F.card*(1/2:ℝ)^E.card)*exp (3+50*(1+4*((j₀:ℝ)+2))))

theorem price_nn (n j₀ : ℕ) (F E : Finset V) : 0 ≤ levelPrice n j₀ F E := by
  have := overhead_pos
  unfold levelPrice wide;positivity

theorem pair_cap (h : Fits n k U T R) (ht : s ≤ span k U T)
    (hj : 1 ≤ j) (hu : j ≤ j₀) (hg : 0 ≤ g) (hg' : g ≤ 1)
    (hsmall : 2*((U:ℝ)+T)*g ≤ 1)
    (hf : |velocity r F-n| ≤ g*n) (he : |velocity r E-n| ≤ g*n)
    {v : V} (hr : r v ≤ R) (hc : E ∩ F = {v}) :
    pairWeight F E (size n k) r (-2*(U:ℝ)/n) s (s+1+j*(100*k)) (s+1+j*(100*k)+100*k) ≤
      levelPrice n j₀ F E := by
  have hl := mul_le_mul_of_nonneg_right hg' (Nat.cast_nonneg (α:=ℝ) n)
  have hf' : velocity r F ≤ 2*n := by linarith only [hl,(abs_le.mp hf).2]
  have he' : velocity r E ≤ 2*n := by linarith only [hl,(abs_le.mp he).2]
  have ha := tilt_window h ht hg hsmall hf he hr hc
  have hw : s+1+j*(100*k)+100*k ≤ s+(j₀+2)*(100*k) := by
    have := Nat.mul_le_mul_right (100*k) hu
    have := h.fine
    rw [Nat.add_mul];omega
  have hb := gap (F:=F) h (by omega) hw he'
  have ho := overhead_pos
  rw [pairWeight,mass_pair hc,inter_comm F E,hc,card_singleton,Nat.cast_one]
  refine mul_le_mul (front_bound h hj hu hf' s).2
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
    (by positivity) (by unfold wide;positivity)
  unfold trend at ha
  linarith only [ha,hb]

end Barrier.Factory
