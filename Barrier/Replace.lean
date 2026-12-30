import Barrier.Walk

noncomputable section
namespace Barrier.Channel
variable {V X : Type} [Fintype V] (q : Channel X V) (P : V → ℕ)

def obs (k : ℕ) (f : (X → ℝ) → ℝ) (w : Tuple V k) :=
  f (fun x => (channel q k).g x w)

def shift (f : (X → ℝ) → ℝ) (v : V) (u : X → ℝ) := f (fun x => u x * q.g x v)

def total (k : ℕ) (f : (X → ℝ) → ℝ) :=
  (channel q k).base.avg fun w => (q.walk P k w).avg fun t =>
    (q.obs k f w - q.obs k f t)^2

def last (k : ℕ) (f : (X → ℝ) → ℝ) :=
  (channel q k).base.avg fun w => q.base.avg fun v => (q.space.part P v).avg fun u =>
    (q.obs (k+1) f (w,v) - q.obs (k+1) f (w,u))^2

theorem last_nn (k) (f) : 0 ≤ q.last P k f :=
  Law.nonneg _ fun _ => Law.nonneg _ fun _ => Law.nonneg _ fun _ => sq_nonneg _

theorem shift_last (k : ℕ) (f) :
    q.base.avg (fun v => q.last P k (q.shift f v)) = q.last P (k+1) f := by
  unfold last
  rw [Law.commute,word_step]
  congr 1
  funext w
  congr 1
  funext v
  have he (u) : q.obs (k+1) (q.shift f v) (w,u) = q.obs (k+2) f ((w,v),u) := by
    simp only [obs,shift,g_next]
    congr 1
    funext x
    exact mul_right_comm ((channel q k).g x w) (q.g x u) (q.g x v)
  simp_rw [he]

theorem triangle (a b c : ℝ) : (a-c)^2 ≤ 2*(a-b)^2 + 2*(b-c)^2 := by
  linarith [sq_nonneg (a+c-2*b)]

theorem total_step (k : ℕ) (f) :
    q.total P (k+1) f ≤ 2 * q.base.avg (fun v => q.total P k (q.shift f v)) +
      2 * q.last P k f := by
  let W := (channel q k).base
  let m v w t := (q.obs (k+1) f (w,v) - q.obs (k+1) f (t,v))^2
  let h t v u := (q.obs (k+1) f (t,v) - q.obs (k+1) f (t,u))^2
  have h₁ : W.avg (fun w => q.base.avg fun v =>
      (q.walk P k w).avg (m v w)) = q.base.avg (fun v => q.total P k (q.shift f v)) := by
    rw [Law.commute]
    rfl
  have h₂ : W.avg (fun w => q.base.avg fun v =>
      (q.walk P k w).avg (fun t => (q.space.part P v).avg (h t v))) = q.last P k f := by
    conv_lhs =>
      arg 2
      ext w
      rw [Law.commute]
    exact q.stationary P k (fun t => q.base.avg fun v => (q.space.part P v).avg (h t v))
  rw [← h₁,← h₂]
  unfold total
  rw [word_step]
  simp only [step]
  rw [← Law.mul,← Law.mul,← Law.add]
  refine W.mono fun w => ?_
  rw [← Law.mul,← Law.mul,← Law.add]
  refine q.base.mono fun v => ?_
  rw [← Law.mul,← Law.mul,← Law.add]
  refine Law.mono _ fun t => ?_
  rw [← Law.mul,← Law.const (q.space.part P v) (2*m v w t),← Law.add]
  exact Law.mono _ fun u => triangle _ _ _

theorem total_bound (k : ℕ) (f) :
    q.total P (k+1) f ≤ 4^k * q.last P k f := by
  induction k generalizing f with
  | zero =>
    rw [pow_zero,one_mul]
    unfold total last
    rw [word_step]
    simp only [step]
    have hc (w t : Tuple V 0) : w = t := Subsingleton.elim (α := Unit) _ _
    refine Law.mono _ fun w => q.base.mono fun v => ?_
    refine le_trans (Law.mono _ (g := fun _ => (q.space.part P v).avg fun u =>
      (q.obs 1 f (w,v) - q.obs 1 f (w,u))^2) ?_) (Law.const _ _).le
    intro t
    rw [hc t w]
  | succ k ih =>
    have h := q.base.mono fun v => ih (q.shift f v)
    rw [Law.mul,shift_last] at h
    refine (q.total_step P _ f).trans ?_
    rw [pow_succ]
    have h₀ := q.last_nn P (k+1) f
    linarith only [h,mul_le_mul_of_nonneg_right (one_le_pow₀
      (by norm_num : (1:ℝ) ≤ 4) (n := k)) h₀]

end Barrier.Channel
