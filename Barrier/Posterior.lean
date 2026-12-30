import Barrier.Law

noncomputable section
namespace Barrier.Law
open Finset

variable {X T : Type*} [Fintype X] [Fintype T] (μ : Law X) (K : X → Law T)

def marginal : Law T where
  p t := μ.avg (fun x => (K x).p t)
  nn t := μ.nonneg (fun x => (K x).nn _)
  unit := by
    rw [← μ.sum univ (fun x t => (K x).p t)]
    simp [unit]

theorem marginal_avg (f : T → ℝ) :
    (μ.marginal K).avg f = μ.avg (fun x => (K x).avg f) := by
  change (∑ t, μ.avg (fun x => (K x).p t) * f t) = _
  simp_rw [← mul']
  exact (μ.sum univ (fun x t => (K x).p t * f t)).symm

open scoped Classical in
def post (t : T) : Law X :=
  if h : (μ.marginal K).p t = 0 then μ else
  { p := fun x => μ.p x * (K x).p t / (μ.marginal K).p t
    nn := fun x => div_nonneg (mul_nonneg (μ.nn _) ((K _).nn _)) ((μ.marginal K).nn _)
    unit := by
      simp only [div_eq_mul_inv,← sum_mul]
      exact mul_inv_cancel₀ h }

theorem bayes (t : T) (x : X) :
    (μ.marginal K).p t * (μ.post K t).p x = μ.p x * (K x).p t := by
  unfold post
  split
  · rename_i h
    have hm : μ.p x * (K x).p t ≤ (μ.marginal K).p t :=
      single_le_sum (f := fun z => μ.p z * (K z).p t)
        (fun z _ => mul_nonneg (μ.nn _) ((K _).nn _)) (mem_univ x)
    rw [h,zero_mul]
    exact le_antisymm (mul_nonneg (μ.nn _) ((K _).nn _)) (hm.trans_eq h)
  · rename_i h
    exact mul_div_cancel₀ _ h

theorem resample (f : T → X → ℝ) :
    (μ.marginal K).avg (fun t => (μ.post K t).avg (f t)) =
      μ.avg (fun x => (K x).avg (fun t => f t x)) := by
  unfold avg
  simp only [mul_sum,← mul_assoc,bayes]
  rw [sum_comm]

def sync : Law (T × X × X) :=
  (μ.marginal K).joint (fun t => (μ.post K t).pair (μ.post K t))

theorem sync_square (f : X × X → ℝ) (t : T) :
    ((μ.marginal K).p t *
        ((μ.post K t).pair (μ.post K t)).avg f)^2 ≤
    (μ.pair μ).avg (fun z => (K z.1).p t * (K z.2).p t * (f z)^2) := by
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (sq_avg _ _) (sq_nonneg _)).trans_eq ?_
  unfold avg
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  simp only [pair,joint]
  have e := μ.bayes K t z.1
  have e' := μ.bayes K t z.2
  calc
    _ = ((μ.marginal K).p t * (μ.post K t).p z.1) *
          ((μ.marginal K).p t * (μ.post K t).p z.2) * f z ^ 2 := by ring
    _ = _ := by rw [e,e']; ring

/-- Cauchy comparison for an arbitrary record channel. An inverse record
mass never occurs on the right. Null records are allowed. -/
theorem synchronize (f : X × X → ℝ) (b : T → ℝ) (hb : ∀ t, 0 < b t) :
    ((μ.sync K).avg (fun z => f z.2))^2 ≤ (∑ t, b t) *
      (μ.pair μ).avg (fun z =>
        (∑ t, (K z.1).p t * (K z.2).p t / b t) * (f z)^2) := by
  unfold sync
  rw [joint_avg]
  let g (z : X × X) t := (K z.1).p t * (K z.2).p t / b t * (f z)^2
  have hgg (z : X × X) : (∑ t, (K z.1).p t * (K z.2).p t / b t) * (f z)^2 = ∑ t, g z t := by rw [sum_mul]
  simp only [hgg]
  rw [(μ.pair μ).sum univ g]
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun t _ => (hb t).le
  · intro t _
    exact nonneg _ fun z => mul_nonneg (div_nonneg (mul_nonneg ((K _).nn _) ((K _).nn _))
      (hb _).le) (sq_nonneg _)
  · intro t _
    refine (μ.sync_square K f t).trans_eq ?_
    rw [← mul]
    congr 1
    funext z
    unfold g
    rw [← mul_assoc,mul_div_cancel₀ _ (hb t).ne']

end Barrier.Law
