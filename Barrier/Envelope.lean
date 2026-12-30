import Barrier.Clock
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section
namespace Barrier
open Finset ErdosAsymptotic.Grid

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [Nonempty U]

theorem all_pr (F : Finset V) (P : V → U → Prop) :
    pr (fun x : V → U => ∀ v ∈ F, P v (x v)) = ∏ v ∈ F, pr (P v) := by
  let R : V → U → Prop := fun _ _ => True
  have hh : pr (fun _ : U => True) = 1 := by simp [pr,bit]
  have h₂ : pr (fun _ : V → U => True) = 1 := by simp [pr,bit]
  have hb : box R = fun _ => True := by ext; simp [box,R]
  have h := box_inter R P F
  rw [hb,h₂] at h
  simpa only [probAt,R,hh,true_and,div_one,one_mul] using h

theorem one_pr (v : V) (P : U → Prop) :
    pr (fun x : V → U => P (x v)) = pr P := by
  simpa using all_pr {v} (fun _ => P)

theorem first_cost (F : Finset V) (P Q : V → U → Prop) (a : V → ℝ)
    (ha : ∀ v ∈ F, pr (fun u => P v u ∧ Q v u) ≤ a v * pr (P v)) :
    pr (fun x : V → U => (∀ v ∈ F, P v (x v)) ∧ ∃ v ∈ F, Q v (x v)) ≤
      (∑ v ∈ F, a v) * ∏ v ∈ F, pr (P v) := by
  let R v u := v ∈ F → P v u
  have he : box R = fun x => ∀ v ∈ F, P v (x v) := rfl
  rw [← all_pr,← he,sum_mul]
  refine (union_bound (I := F) (Q := fun v x => box R x ∧ Q v (x v)) ?_).trans
    (sum_le_sum fun v hv => ?_)
  · rintro x ⟨hx,v,hv,hh⟩
    exact ⟨v,hv,hx,hh⟩
  have h := box_inter R Q {v}
  simp only [mem_singleton,forall_eq,prod_singleton] at h
  change pr _ ≤ _
  rw [h,mul_comm]
  have hp := pr_nn (P v)
  rcases hp.eq_or_lt with hp|hp
  · have hb : pr (box R) = 0 := by
      rw [he,all_pr]
      exact prod_eq_zero hv hp.symm
    simp [hb]
  apply mul_le_mul_of_nonneg_right _ (pr_nn _)
  unfold probAt
  simp only [R,hv,true_implies]
  exact (div_le_iff₀ hp).mpr (ha v hv)

omit [Fintype V] [DecidableEq V] [Nonempty U] in
theorem envelope (F : Finset V) (P : V → U → Prop) (x : V → ℝ)
    (hx : ∀ v ∈ F, pr (P v) ≤ (1+x v)/2) :
    (∏ v ∈ F, pr (P v)) ≤ (1/2:ℝ)^F.card * Real.exp (∑ v ∈ F, x v) := by
  rw [Real.exp_sum,← prod_const,← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => pr_nn _) fun v hv => (hx _ hv).trans ?_
  linarith only [Real.add_one_le_exp (x v)]

namespace Rows
variable {R : Type*} (M : System V U R)

def delta (t : ℕ) (v : V) := 2*pr (fun u => M.time v u ≤ t)-1

theorem min_cost (F : Finset V) (t : ℕ) (p : V → ℝ)
    (hp : ∀ v ∈ F, 0 ≤ p v)
    (hm : ∀ v ∈ F, pr (fun u => M.time v u = t+1) ≤ p v)
    (hc : ∀ v ∈ F, pr (fun u => M.time v u ≤ t) ≤ 2/3) :
    pr (minAt M F (t+1)) ≤
      (3*∑ v ∈ F, p v) * ((1/2:ℝ)^F.card * Real.exp (-(∑ v ∈ F, delta M t v))) := by
  let P v u := t+1 ≤ M.time v u
  have he (v) : pr (P v) = 1 - pr (fun u => M.time v u ≤ t) := by
    have h := pr_split (fun _ : U => True) (fun u => M.time v u ≤ t)
    have e : P v = (fun u => ¬ M.time v u ≤ t) := by ext; unfold P; omega
    simp only [true_and,← e,show pr (fun _ : U => True) = 1 by simp [pr,bit]] at h
    linarith only [h]
  rw [mul_sum]
  refine (first_cost F P (fun v u => M.time v u = t+1) (fun v => 3*p v) ?_).trans ?_
  · intro v hv
    refine (pr_mono fun u h => h.2).trans ((hm v hv).trans ?_)
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_left (hc v hv) (hp v hv)]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun v hv => mul_nonneg (by norm_num) (hp v hv))
  rw [← sum_neg_distrib]
  apply envelope
  intro v _
  rw [he]
  unfold delta
  linarith

theorem bad_cost :
    (M.limit+1:ℝ) * pr (bad M) ≤
      ∑ e ∈ M.rows, (1/2:ℝ)^(M.edge e).card *
        Real.exp (∑ v ∈ M.edge e, delta M M.last v) := by
  classical
  have hh (x : V → U) : (M.limit+1:ℝ) * bit (bad M x) ≤
      ∑ e ∈ M.rows, bit (contained M M.last x e) := by
    simp only [bit,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    split
    · rename_i h
      rw [mul_one]
      exact_mod_cast (show M.limit+1 ≤ (activeList M M.last x).card from h)
    · rw [mul_zero]; positivity
  unfold pr
  rw [← exp_mul]
  refine (E_mono hh).trans ?_
  rw [E_sum M.rows (fun x e => bit (contained M M.last x e))]
  refine sum_le_sum fun e _ => ?_
  unfold contained arrived
  change pr _ ≤ _
  rw [all_pr _ (fun v u => M.time v u ≤ M.last)]
  apply envelope
  intro v _
  unfold delta
  linarith

end Rows
end Barrier
