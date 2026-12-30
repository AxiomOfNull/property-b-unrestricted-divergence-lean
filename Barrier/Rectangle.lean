import Barrier.Exponential
import Barrier.Incidence

noncomputable section
namespace Barrier.Pack
open Finset Real Barrier.Matrix
variable {Z X Y : Type} [Fintype X] [Fintype Y] [Fintype Z]

omit [Fintype Z] in
theorem power_sample (p : Channel Z X) (k : ℕ) (z : Z) :
    (p.power k).sample z = (p.sample z).iid (Fin k) := by
  have ext (s t : Law (Fin k → X)) (he : s.p = t.p) : s = t := by
    cases s; cases t
    simp only at he
    subst_vars
    rfl
  apply ext
  funext w
  simp only [Channel.power,Channel.sample,Law.iid,Law.word,prod_mul_distrib]

variable (μ : Law Z) (p : Channel Z X) (q : Channel Z Y)
    (g : X → Y → ℝ)
def actual := μ.avg fun z => (p.sample z).avg fun x => (q.sample z).avg (g x)
def block (k : ℕ) := (p.power k).tensor (q.power k)

theorem average (k : ℕ) :
    μ.avg (fun z => ((block p q k).sample z).avg (fun w => W g univ w.1 w.2)) =
      ((k:ℝ)^2) * actual μ p q g := by
  simp only [W,block,Channel.tensor_sample,power_sample,Law.pair_avg,Law.sum]
  have h (z : Z) (i : Fin k × Fin k) :
      ((p.sample z).iid (Fin k)).avg (fun u => ((q.sample z).iid (Fin k)).avg
        (fun v => g (u i.1) (v i.2))) =
      (p.sample z).avg (fun x => (q.sample z).avg (g x)) := by
    simp_rw [Law.iid_one _ i.2 (g _)]
    exact Law.iid_one _ i.1 (fun x => (q.sample z).avg (g x))
  simp_rw [h]
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,
    actual,sq]

theorem compare {t : ℝ} (hg : ∀ x y, |g x y| ≤ 1) (ht : 0 < t) (ht' : t ≤ 1/2)
    (k : ℕ) (hc : Cut p.base q.base g (small t (k*k))) :
    exp (t*(k:ℝ)^2*actual μ p q g) ≤
      (μ.pair μ).avg (block p q k).energy * exp (3*t^2*(k:ℝ)^2) := by
  let Q := block p q k
  let U (w : (Fin k → X) × (Fin k → Y)) := W g univ w.1 w.2
  let F w := exp (t/2 * U w)
  have h₀ := Law.exp_avg (μ.marginal Q.sample) (fun w => t/2 * U w)
  rw [Law.mul,Law.marginal_avg,show μ.avg (fun x => (Q.sample x).avg U) = _ from average μ p q g k] at h₀
  have h₁ := pow_le_pow_left₀ (exp_pos _).le h₀ 2
  rw [← exp_natCast_mul,show (2:ℕ)*(t/2*((k:ℝ)^2 * actual μ p q g)) =
        t*(k:ℝ)^2*actual μ p q g by push_cast; ring] at h₁
  change _ ≤ ((μ.marginal Q.sample).avg F)^2 at h₁
  rw [Law.marginal_avg,Q.density_change] at h₁
  have h₂ := Q.base.cs (fun w => Q.density μ w * F w) (fun w => Q.density μ w^2)
    (fun w => F w^2) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (fun _ => (mul_pow _ _ _).le)
  rw [Q.density_sq] at h₂
  refine (h₁.trans h₂).trans (mul_le_mul_of_nonneg_left ?_ (Law.nonneg _ Q.en_nn))
  have he (w) : F w^2 = exp (t*U w) := by
    unfold F; rw [← exp_natCast_mul]; push_cast; ring_nf
  simp_rw [he]
  have hh := mgf p.base q.base g hg ht ht' _ hc (univ : Finset (Fin k × Fin k)) (by simp)
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,← sq] at hh
  exact hh

end Barrier.Pack
