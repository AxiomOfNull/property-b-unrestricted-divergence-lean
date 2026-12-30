import Barrier.Compact
import Barrier.Words

noncomputable section
namespace Barrier.Channel
open Finset

variable {V X : Type} [Fintype V] (q : Channel X V) (P : V → ℕ)

noncomputable def walk : (k : ℕ) → Tuple V k → Law (Tuple V k)
  | 0, _ => (channel q 0).base
  | k+1, (w,v) => (walk k w).pair (q.space.part P v)

def collapse : Channel X V where
  base := q.base
  pos := q.pos
  g x v := (q.space.part P v).avg (q.g x)
  nn x _v := Law.nonneg _ (q.nn x)
  norm x := (q.space.stable P _).trans (q.norm x)

theorem collapse_base (k : ℕ) :
    (channel (q.collapse P) k).base = (channel q k).base := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (channel (q.collapse P) k).base.pair q.base = (channel q k).base.pair q.base
    rw [ih]

theorem word_step (k : ℕ) (f : Tuple V (k+1) → ℝ) :
    (channel q (k+1)).base.avg f =
      (channel q k).base.avg (fun w => q.base.avg (fun v => f (w,v))) :=
  Law.pair_avg (channel q k).base q.base f

theorem step (k : ℕ) (w : Tuple V k) (v : V) (f : Tuple V (k+1) → ℝ) :
    (q.walk P (k+1) (w,v)).avg f =
      (q.walk P k w).avg (fun t => (q.space.part P v).avg (fun u => f (t,u))) :=
  Law.pair_avg (q.walk P k w) (q.space.part P v) f

theorem stationary (k : ℕ) (f : Tuple V k → ℝ) :
    (channel q k).base.avg (fun w => (q.walk P k w).avg f) = (channel q k).base.avg f := by
  induction k with
  | zero =>
    change (channel q 0).base.avg (fun _ => (channel q 0).base.avg f) = _
    rw [Law.const]
  | succ k ih =>
    rw [word_step,word_step]
    simp only [step]
    conv_lhs =>
      arg 2
      ext w
      rw [Law.commute q.base (q.walk P k w)]
    have hs (t : Tuple V k) :
        q.base.avg (fun v => (q.space.part P v).avg (fun u => f (t,u))) =
        q.base.avg (fun u => f (t,u)) := q.space.stable P _
    simp_rw [hs]
    exact ih (fun w => q.base.avg (fun u => f (w,u)))

theorem g_next (k : ℕ) (x : X) (w : Tuple V k) (v : V) :
    (channel q (k+1)).g x (w,v) = (channel q k).g x w * q.g x v := rfl

theorem walk_g (k : ℕ) (x : X) (w : Tuple V k) :
    (q.walk P k w).avg ((channel q k).g x) = (channel (q.collapse P) k).g x w := by
  induction k with
  | zero => exact Law.const _ 1
  | succ k ih =>
    obtain ⟨t,v⟩ := w
    rw [step]
    simp only [g_next,Law.mul,Law.mul',ih]
    rfl

variable [Fintype X] (μ : Law X)

theorem walk_density (k : ℕ) (w : Tuple V k) :
    (q.walk P k w).avg ((channel q k).density μ) = (channel (q.collapse P) k).density μ w := by
  unfold density
  rw [Law.commute]
  simp_rw [walk_g q P k _ w]

end Barrier.Channel
