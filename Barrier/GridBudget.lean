import Barrier.Integral
import Barrier.Window
noncomputable section
namespace Barrier.Plant
open Finset ErdosAsymptotic.Grid
variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [Nonempty U]
  {τ : V → U → ℕ} {r : V → ℝ} {L : ℕ}

theorem loss_nn (hr : ∀ v, 0 ≤ r v) {f : Finset V → ℝ} (hf : Monotone f) (S : Finset V) :
    0 ≤ loss r f S :=
  sum_nonneg fun v _ => mul_nonneg (hr v) (sub_nonneg.mpr (hf (erase_subset _ _)))

/-- Equation (7), finite grid. Ties allowed, D can depend on the finite instance. -/
theorem budget {D W : ℝ} (hD : 0 < D) (hr : ∀ v, 0 ≤ r v)
    (hm : Mesh τ (fun v => r v / D) L)
    (P : Finset V) (q : ℕ → ℝ) (hw : 0 ≤ W)
    (hq : ∀ t < L, q t * pr (fun y => P ⊆ mask τ (t+1) y) * D ≤ W)
    (f : Finset V → ℝ) (hf : Monotone f) (hu : ∀ s, 0 ≤ f s ∧ f s ≤ 1) :
    ∑ t ∈ range L, q t * E (fun x => bit (P ⊆ mask τ (t+1) x) *
      loss r (pin P f) (mask τ (t+1) x)) ≤ 2*W := by
  have hp : Monotone (pin P f) := fun _ _ h => hf (union_subset_union h Subset.rfl)
  let d := fun v => r v / D
  have hd (v) : 0 ≤ d v := div_nonneg (hr v) hD.le
  have hs (S : Finset V) : loss r (pin P f) S = D * loss d (pin P f) S := by
    rw [loss,loss,mul_sum]
    exact sum_congr rfl fun v _ => by rw [← mul_assoc]; unfold d; rw [mul_div_cancel₀ _ hD.ne']
  rw [mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (integrated hm hp (fun s => hu _)) hw)
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [planted]
  simp_rw [hs,factor]
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hq _ (mem_range.mp ht)) (E_nn fun _ => loss_nn hd hp _)

end Barrier.Plant

namespace Barrier.Rows
open Finset ErdosAsymptotic.Grid Clock Plant
variable {V R : Type*} [Fintype V] [DecidableEq V] {D L : ℕ} [NeZero D]
    {M : System V (Fin D) R} {b r : V → ℕ}

omit [DecidableEq V] in
theorem Window.mesh (h : Window M b r 0 L) (hd : 6 * (∑ v, (r v:ℝ)) ≤ D) :
    Mesh M.time (fun v => (r v:ℝ)/D) L := by
  intro t ht
  have hD : (0:ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  constructor
  · intro v
    have hh : 3 * (b v + r v*(t+1)) ≤ 2*D := le_trans (by gcongr; omega) (h.upper v)
    have he : arrives M.time t v = @segment D (b v) (r v) t 1 := by
      ext u
      simp only [Clock.segment,h.rule,arrives]
      omega
    rw [Nat.mul_add (r v),mul_one] at hh
    rw [he,mass (h.speed v) (by omega),mul_one,min_eq_left (by omega)]
  · refine le_trans (b:=∑ v, 3*((r v:ℝ)/D)) (sum_le_sum fun v _ => ?_) ?_
    · have hm := (h.margin (Nat.zero_le _) ht v).1
      refine (div_le_iff₀ (by linarith)).mpr ?_
      have hp : 0 ≤ (r v:ℝ)/D := by positivity
      linarith only [mul_le_mul_of_nonneg_left hm hp]
    · simp_rw [div_eq_mul_inv (r _ : ℝ)]
      rw [← mul_sum,← sum_mul,← div_eq_mul_inv,← mul_div_assoc,div_le_iff₀ hD]
      linarith

end Barrier.Rows
