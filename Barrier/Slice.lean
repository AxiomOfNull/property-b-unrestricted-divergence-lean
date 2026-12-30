import Barrier.Channel

/-! Trimmed predictors. The large entry cutoff is on a density relative
to a probability measure. Only one-coordinate squared slice bounds enter. -/
noncomputable section
namespace Barrier
open Finset
variable {A B V X : Type*} [Fintype A] [Fintype B] [Fintype V]

def gram (ν : Law V) (a b : V → ℝ) := ν.avg (fun v => a v*b v)

theorem gram_nn (ν : Law V) {a b : V → ℝ} (ha : ∀ v, 0 ≤ a v) (hb : ∀ v, 0 ≤ b v) :
    0 ≤ gram ν a b := ν.nonneg fun _ => mul_nonneg (ha _) (hb _)

theorem gram_le (ν : Law V) (a b : V → ℝ) {R : ℝ} (ha : ν.avg (fun v => a v^2) ≤ R)
    (hb : ν.avg (fun v => b v^2) ≤ R) : gram ν a b ≤ R := by
  have h := ν.mono (f := fun v => 2*(a v*b v)) (g := fun v => a v^2 + b v^2)
    (fun v => by nlinarith [sq_nonneg (a v-b v)])
  rw [Law.mul,Law.add] at h
  unfold gram
  linarith

structure Sliced (β : Law B) (ν : Law V) (f : A → B → V → ℝ) (L R : ℝ) : Prop where
  nn : ∀ a b v, 0 ≤ f a b v
  high : ∀ a b v, L * f a b v ≤ f a b v ^ 2
  row : ∀ a b, ν.avg (fun v => f a b v ^ 2) ≤ R
  col : ∀ a v, β.avg (fun b => f a b v ^ 2) ≤ R

variable {β : Law B} {ν : Law V} {f : A → B → V → ℝ} {L R : ℝ}
omit [Fintype A] in
theorem Sliced.gram_sq (h : Sliced β ν f L R) (hL : 0 < L) (hR : 0 ≤ R) (a : A) :
    β.avg (fun b => β.avg (fun c => gram ν (f a b) (f a c) ^ 2)) ≤ R*(R/L)^2 := by
  have light (v) : β.avg (fun b => f a b v) ≤ R/L := by
    rw [le_div_iff₀ hL,mul_comm,← Law.mul]
    exact (β.mono fun b => h.high a b v).trans (h.col a v)
  have hmean : β.avg (fun b => β.avg (fun c => gram ν (f a b) (f a c))) ≤ (R/L)^2 := by
    unfold gram
    simp_rw [Law.commute β ν (fun c v => f a _ v * f a c v),Law.mul]
    rw [Law.commute β ν (fun b v => f a b v * β.avg (fun c => f a c v))]
    simp only [Law.mul']
    refine le_trans (ν.mono (g := fun _ => (R/L)^2) ?_) (ν.const _).le
    intro v
    rw [sq]
    exact mul_self_le_mul_self (β.nonneg fun _ => h.nn _ _ _) (light v)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmean hR)
  rw [← Law.mul]
  refine β.mono fun b => ?_
  rw [← Law.mul]
  refine β.mono fun c => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (gram_le ν _ _ (h.row a b) (h.row a c))
    (gram_nn _ (h.nn _ _) (h.nn _ _))

theorem Sliced.mixed [Fintype X] (μ : Law X) (q : Channel X A) (r : Channel X B)
    (h : Sliced r.base ν f L R) (hL : 0 < L) (hR : 0 ≤ R) :
    (μ.avg (fun x => (q.sample x).avg (fun a =>
      (r.sample x).avg (fun b => (r.sample x).avg (fun c =>
        gram ν (f a b) (f a c)))))) ^ 2 ≤
    (μ.pair μ).avg (fun z => q.energy z * (r.energy z)^2) * (R*(R/L)^2) := by
  let Q := q.tensor (r.tensor r)
  let F (z : A × B × B) := gram ν (f z.1 z.2.1) (f z.1 z.2.2)
  have he : μ.avg (fun x => (Q.sample x).avg F) =
      μ.avg (fun x => (q.sample x).avg (fun a =>
        (r.sample x).avg (fun b => (r.sample x).avg (fun c =>
          gram ν (f a b) (f a c))))) := by
    simp only [Q,F,Channel.tensor_sample,Law.pair_avg]
  rw [← he,Q.density_change]
  refine (Q.base.cs _ (fun t => Q.density μ t ^ 2) (fun t => F t ^ 2)
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) (fun _ => (mul_pow _ _ _).le)).trans ?_
  rw [Q.density_sq]
  have he' : Q.energy = (fun z => q.energy z * (r.energy z)^2) := by
    funext z; simp only [Q,Channel.tensor_energy,sq]
  rw [← he']
  refine mul_le_mul_of_nonneg_left ?_ (Law.nonneg _ Q.en_nn)
  change (q.base.pair (r.base.pair r.base)).avg _ ≤ _
  simp only [Law.pair_avg,F]
  exact (q.base.mono (h.gram_sq hL hR)).trans_eq (q.base.const _)

end Barrier
