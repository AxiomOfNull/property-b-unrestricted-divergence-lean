import Barrier.Band

noncomputable section
namespace Barrier.Rows
open Finset ErdosAsymptotic.Grid
open scoped Classical
variable {V R ι : Type} [Fintype V] [DecidableEq V] {D : ℕ} [NeZero D]
    (M : System V (Fin D) R) (F : Finset V)

open Triples Plant
variable {r b : V → ℕ} {n Q H e : ℝ} {L : ℕ} {hn : 0 < velocity r F}

theorem present {d w : ℕ} (ht : Band M b r L)
    (hd : d ≤ w) (hw : w ≤ L) (v : V) :
    pr (fun u => M.time v u ≤ w ∧ d < M.time v u) =
      (r v:ℝ)*((w-d:ℕ):ℝ)/D := by
  have he : (fun u => M.time v u ≤ w ∧ d < M.time v u) =
      @Clock.segment D (b v) (r v) d (w-d) := by
    ext u; simp only [ht.rule,Clock.segment];omega
  have hh : 100*(b v+r v*w) ≤ 99*D := le_trans (by gcongr) (ht.upper v)
  have h₁ : b v+r v*d ≤ b v+r v*w := by gcongr
  rw [he,Clock.mass (ht.speed v) (by omega),min_eq_left, Nat.cast_mul]
  rw [Nat.mul_sub];omega

theorem conditional {I : Type} (p : Plan V I (Fin D)) (he : p.time = M.time)
    {d w : ℕ} (ht : Band M b r L) (hd : d ≤ w) (hw : w ≤ L)
    {Y : Finset V} {v : V} (hv : v ∈ Y) :
    probAt (p.R w Y) v (p.above d Y v) = (r v:ℝ)*((w-d:ℕ):ℝ)/D /
      pr (fun u => M.time v u ≤ w) := by
  unfold probAt Plan.R cell Plan.above Plan.seen
  simp only [he,hv,iff_true,ite_true]
  rw [present M ht hd hw v]

theorem high_plan {d w : ℕ} (ht : Band M b r L) (hd : d ≤ w) (hw : w ≤ L)
    (hp : 0 < n) (hh : 100*((w-d:ℕ):ℝ)*n ≤ e*D) (Y : Finset V) :
    (contactPlan M F r hn n Q H e).highBound d w Y := by
  intro v
  have hD : (0:ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have h₀ : 0 ≤ e := nonneg_of_mul_nonneg_left (le_trans (by positivity) hh) hD
  by_cases hv : v ∈ Y
  case neg =>
    simp only [probAt,Plan.above,Plan.seen,hv,ite_false,Nat.not_lt_zero,and_false]
    change pr (fun _ : Fin D => False) / _ ≤ e * (r v:ℝ) / n
    simp [pr,E,bit];positivity
  have hi := (ht.margin hw v).1
  have hq : (0:ℝ) < pr (fun u => M.time v u ≤ w) := lt_of_lt_of_le (by norm_num) hi
  let p := contactPlan M F r hn n Q H e
  have htime : p.time = M.time := rfl
  have he := conditional M p htime ht hd hw hv
  rw [he]
  change _ ≤ e*(r v:ℝ)/n
  rw [div_le_div_iff₀ hq hp,div_mul_eq_mul_div,div_le_iff₀ hD]
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) (r v)),
    mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ e*(r v:ℝ)*D)]

end Barrier.Rows
