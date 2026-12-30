import Barrier.Clock

noncomputable section
namespace Barrier.Plant
open Finset ErdosAsymptotic.Grid
variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [Nonempty U]

omit [Fintype V] in
theorem stay (p : V → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) (s : Finset V) :
    1 - ∑ v ∈ s, p v ≤ ∏ v ∈ s, (1 - p v) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    rw [sum_insert hv,prod_insert hv]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hp v).2))
    linarith only [mul_nonneg (hp v).1 (sum_nonneg (s:=s) fun w _ => (hp w).1)]

def alone (A : V → U → Prop) (v : V) (y : V → U) :=
  A v (y v) ∧ ∀ w, w ≠ v → ¬ A w (y w)

theorem single (R A : V → U → Prop) (v : V)
    (h : ∑ w, probAt R w (A w) ≤ 1/2) :
    pr (box R) * probAt R v (A v) ≤
      2 * pr (fun y => box R y ∧ alone A v y) := by
  classical
  by_cases he : ∃ w, pr (R w) = 0
  · obtain ⟨w,hw⟩ := he
    rw [box_prod,prod_eq_zero (mem_univ w) hw,zero_mul]
    exact mul_nonneg (by norm_num) (pr_nn _)
  let Q (w : V) (u : U) := if w = v then A w u else ¬A w u
  have heq : (fun y => box R y ∧ alone A v y) =
      (fun y => box R y ∧ ∀ w ∈ univ, Q w (y w)) := by
    ext y
    simp only [alone,mem_univ,forall_true_left]
    exact and_congr_right fun _ => ⟨fun ha w => by
      by_cases hw : w = v
      · subst w; simpa [Q] using ha.1
      · simpa [Q,hw] using ha.2 w hw,
      fun ha => ⟨by simpa [Q] using ha v,fun w hw => by simpa [Q,hw] using ha w⟩⟩
  rw [heq,box_inter,← mul_prod_erase _ _ (mem_univ v)]
  have hm (w) (hw : w ∈ univ.erase v) :
      probAt R w (Q w) = 1-probAt R w (A w) := by
    have hp : pr (R w) ≠ 0 := fun hh => he ⟨w,hh⟩
    apply mul_left_cancel₀ hp
    rw [prob_mul,mul_sub,mul_one,prob_mul]
    simp only [Q, (mem_erase.mp hw).1,ite_false]
    linarith only [pr_split (R w) (A w)]
  rw [prod_congr rfl hm,show Q v = A v by funext u; simp [Q]]
  have hs := stay (fun w => probAt R w (A w)) (fun w => prob_bounds R w (A w)) (univ.erase v)
  have hs' := (sum_le_sum_of_subset_of_nonneg (erase_subset v univ)
    (fun w _ _ => (prob_bounds R w (A w)).1)).trans h
  have hh : 1/2 ≤ ∏ w ∈ univ.erase v, (1 - probAt R w (A w)) := by linarith
  have hp := mul_nonneg (pr_nn (box R)) (prob_bounds R v (A v)).1
  linarith only [mul_le_mul_of_nonneg_left hh hp]

def mask (τ : V → U → ℕ) (t : ℕ) (y : V → U) :=
  univ.filter fun v => τ v (y v) ≤ t

def cell (τ : V → U → ℕ) (t : ℕ) (S : Finset V) (v : V) (u : U) :=
  τ v u ≤ t ↔ v ∈ S

omit [DecidableEq V] [Fintype U] [Nonempty U] in
theorem cell_eq (τ : V → U → ℕ) (t : ℕ) (S : Finset V) (y) :
    box (cell τ t S) y ↔ mask τ t y = S := by
  simp [box,cell,mask,Finset.ext_iff]

def arrives (τ : V → U → ℕ) (t : ℕ) (v : V) (u : U) := τ v u = t+1

def Mesh (τ : V → U → ℕ) (r : V → ℝ) (L : ℕ) :=
  ∀ t < L, (∀ v, r v = pr (arrives τ t v)) ∧
    ∑ v, r v / pr (fun u => τ v u ≤ t+1) ≤ 1/2

omit [Fintype V] in
theorem hazard (τ : V → U → ℕ) (t : ℕ) (S : Finset V) (v : V) :
    probAt (cell τ (t+1) S) v (arrives τ t v) =
      if v ∈ S then pr (arrives τ t v) / pr (fun u => τ v u ≤ t+1) else 0 := by
  by_cases hv : v ∈ S
  · simp only [probAt,cell,hv,iff_true,ite_true]
    congr 1
    · exact pr_congr fun u => by unfold arrives; omega
    · exact pr_congr fun u => by simp [cell,hv]
  · have h (u) : ¬(cell τ (t+1) S v u ∧ arrives τ t v u) := by
      exact fun hh => hv (hh.1.mp hh.2.le)
    simp [probAt,hv,pr,h,bit]

end Barrier.Plant
