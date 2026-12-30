import Barrier.Posterior

noncomputable section
open Finset
namespace Barrier.Law
variable {T : Type*} [Fintype T] (q : Law T)
variable (I : Type*) [Fintype I] [DecidableEq I]

def word (b : T → ℝ) (w : I → T) : ℝ := ∏ i, b (w i)

theorem word_sum (b : T → ℝ) :
    ∑ w : I → T, word I b w = (∑ t, b t)^Fintype.card I := by
  simpa only [word,prod_const,card_univ] using (Fintype.prod_sum (fun (_ : I) t => b t)).symm

def iid : Law (I → T) where
  p := word I q.p
  nn w := prod_nonneg fun _ _ => q.nn _
  unit := by rw [word_sum,q.unit,one_pow]

def overlap (q q' : Law T) (b : T → ℝ) := ∑ t, q.p t * q'.p t / b t

theorem overlap_iid (q' : Law T) (b : T → ℝ) :
    overlap (q.iid I) (q'.iid I) (word I b) = overlap q q' b ^ Fintype.card I := by
  simpa only [iid,overlap,word,prod_div_distrib,prod_mul_distrib] using
    word_sum I (fun t => q.p t * q'.p t / b t)

theorem overlap_pair {U : Type*} [Fintype U] (q' : Law T) (r r' : Law U)
    (b : T → ℝ) (c : U → ℝ) :
    overlap (q.pair r) (q'.pair r') (fun z => b z.1*c z.2) =
      overlap q q' b * overlap r r' c := by
  simp only [overlap,pair,joint,Fintype.sum_prod_type,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro u _
  simp only [div_eq_mul_inv,mul_inv]
  ring

variable {I}
theorem iid_prod (f : I → T → ℝ) :
    (q.iid I).avg (fun w => ∏ i, f i (w i)) = ∏ i, q.avg (f i) := by
  simp only [avg,iid,word,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i t => q.p t * f i t)).symm

theorem iid_one (i : I) (f : T → ℝ) :
    (q.iid I).avg (fun w => f (w i)) = q.avg f := by
  let g (j : I) (t : T) := if j = i then f t else 1
  have h := q.iid_prod g
  have e (w : I → T) : ∏ j, g j (w j) = f (w i) := by simp [g]
  have e' (j : I) : q.avg (g j) = if j = i then q.avg f else 1 := by
    by_cases hj : j = i <;> simp [g,hj]
  simpa only [e,e',prod_ite_eq',mem_univ,ite_true] using h

theorem iid_two {i j : I} (hij : i ≠ j) (f : T → T → ℝ) :
    (q.iid I).avg (fun w => f (w i) (w j)) = q.avg (fun x => q.avg (f x)) := by
  classical
  have h (a b : T) : (q.iid I).avg (fun w =>
      (if a = w i then (1:ℝ) else 0) * (if b = w j then 1 else 0)) = q.p a * q.p b := by
    let g (u : I) (t : T) := (if u = i then if a = t then (1:ℝ) else 0 else 1) *
      (if u = j then if b = t then (1:ℝ) else 0 else 1)
    have e (w : I → T) : ∏ u, g u (w u) =
        (if a = w i then (1:ℝ) else 0) * (if b = w j then 1 else 0) := by
      simp only [g,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true]
    have e' (u : I) : q.avg (g u) =
        (if u = i then q.p a else 1) * (if u = j then q.p b else 1) := by
      by_cases hi : u = i
      · subst u; simp [g,hij,avg]
      by_cases hj : u = j
      · subst u; simp [g,hij.symm,avg]
      simp [g,hi,hj]
    simpa only [e,e',prod_mul_distrib,prod_ite_eq',mem_univ,ite_true] using q.iid_prod g
  let v (w : I → T) a b := ((if a = w i then (1:ℝ) else 0) *
      (if b = w j then 1 else 0)) * f a b
  have hv (w) : f (w i) (w j) = ∑ a, ∑ b, v w a b := by simp [v]
  simp_rw [hv]
  rw [sum _ univ (fun w a => ∑ b, v w a b)]
  apply sum_congr rfl
  intro a _
  rw [sum _ univ (fun w b => v w a b)]
  unfold v
  simp_rw [mul',h]
  simp [avg,mul_sum,mul_assoc]

end Barrier.Law
