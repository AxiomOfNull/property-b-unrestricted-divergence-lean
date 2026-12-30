import Barrier.Continuation

noncomputable section
namespace Barrier
open Finset ErdosAsymptotic.Grid
variable {V U H : Type*} [Fintype V] [DecidableEq V] [Fintype U] [Nonempty U]

def box (R : V → U → Prop) (x : V → U) := ∀ v, R v (x v)
def probAt (R : V → U → Prop) (v : V) (A : U → Prop) : ℝ :=
  pr (fun u => R v u ∧ A u) / pr (R v)

def past (S : V → Prop) (r : ℕ → V → U → H) (i : ℕ) (x : V → U) (v : V) (u : U) :=
  S v → r i v u = r i v (x v)

omit [Fintype V] [DecidableEq V] [Fintype U] [Nonempty U] in
theorem past_eq (S : V → Prop) (r : ℕ → V → U → H) (i : ℕ) (x y : V → U) :
    box (past S r i x) y ↔ part S r i y = part S r i x := by
  exact ⟨fun h => funext fun v => h v.val v.property,
    fun h v hv => congrFun h ⟨v,hv⟩⟩

theorem box_prod (R : V → U → Prop) : pr (box R) = ∏ v, pr (R v) := by
  have e (x : V → U) : bit (box R x) = ∏ v, bit (R v (x v)) := by
    rw [← bit_all]
    simp [box]
  unfold pr
  simp_rw [e]
  exact E_prod (fun v u => bit (R v u))

omit [Fintype V] [DecidableEq V] [Nonempty U] in
theorem prob_bounds (R : V → U → Prop) (v : V) (A : U → Prop) :
    0 ≤ probAt R v A ∧ probAt R v A ≤ 1 := by
  unfold probAt
  refine ⟨div_nonneg (pr_nn _) (pr_nn _), ?_⟩
  rcases (pr_nn (R v)).eq_or_lt with h|h
  · simp [← h]
  rw [div_le_iff₀ h, one_mul]
  exact pr_mono fun _ h => h.1

omit [Fintype V] [DecidableEq V] [Nonempty U] in
theorem prob_mul (R : V → U → Prop) (v : V) (A : U → Prop) :
    pr (R v) * probAt R v A = pr (fun u => R v u ∧ A u) := by
  unfold probAt
  rcases (pr_nn (R v)).eq_or_lt with h|h
  · have hz : pr (fun u => R v u ∧ A u) ≤ pr (R v) := pr_mono fun _ h => h.1
    rw [← h, zero_mul]
    exact le_antisymm (pr_nn _) (hz.trans_eq h.symm)
  exact mul_div_cancel₀ _ h.ne'

/-- Exact fiber identity including empty cells. -/
theorem box_inter (R : V → U → Prop) (A : V → U → Prop) (Z : Finset V) :
    pr (fun x => box R x ∧ ∀ v ∈ Z, A v (x v)) =
      pr (box R) * ∏ v ∈ Z, probAt R v (A v) := by
  let Q v u := R v u ∧ (v ∈ Z → A v u)
  have e : (fun x => box R x ∧ ∀ v ∈ Z, A v (x v)) = box Q := by
    funext x
    exact propext ⟨fun h v => ⟨h.1 v,h.2 v⟩,fun h =>
      ⟨fun v => (h v).1,fun v => (h v).2⟩⟩
  rw [e, box_prod, box_prod]
  conv_rhs =>
    rhs
    rw [show Z = univ.filter (fun v => v ∈ Z) from by simp]
  rw [prod_filter, ← prod_mul_distrib]
  refine prod_congr rfl fun v _ => ?_
  by_cases hv : v ∈ Z
  · simp [Q,hv,prob_mul]
  · simp [Q,hv]

theorem box_miss (R : V → U → Prop) (A : V → U → Prop) (Z : Finset V) :
    pr (fun x => box R x ∧ ¬∃ v ∈ Z, A v (x v)) =
      pr (box R) * ∏ v ∈ Z, (1 - probAt R v (A v)) := by
  by_cases h0 : ∃ v, pr (R v) = 0
  · obtain ⟨v,hv⟩ := h0
    have h : pr (box R) = 0 := by
      rw [box_prod]
      exact prod_eq_zero (mem_univ v) hv
    rw [h,zero_mul]
    exact le_antisymm ((pr_mono (fun x hx => hx.1)).trans_eq h) (pr_nn _)
  have he (v) : probAt R v (fun u => ¬ A v u) = 1-probAt R v (A v) := by
    have hh : pr (R v) ≠ 0 := fun h => h0 ⟨v,h⟩
    apply mul_left_cancel₀ hh
    rw [prob_mul,mul_sub,mul_one,prob_mul]
    linarith only [pr_split (R v) (A v)]
  have h := box_inter R (fun v u => ¬ A v u) Z
  simp_rw [he] at h
  refine (pr_congr ?_).trans h
  intro x
  simp

omit [Fintype V] [DecidableEq V] [Fintype U] [Nonempty U] in
theorem prod_miss (p : V → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) (Z : Finset V) :
    (1 + ∑ v ∈ Z, p v) * ∏ v ∈ Z, (1 - p v) ≤ 1 := by
  classical
  induction Z using Finset.induction_on with
  | empty => simp
  | @insert v Z hv ih =>
    rw [sum_insert hv,prod_insert hv,← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (prod_nonneg
      (fun x (_ : x ∈ Z) => sub_nonneg.mpr (hp x).2))) ih
    have hh : 0 ≤ p v * ∑ u ∈ Z, p u := mul_nonneg (hp v).1 (sum_nonneg fun u _ => (hp u).1)
    linarith only [hh,sq_nonneg (p v)]

theorem box_hit (R : V → U → Prop) (A : V → U → Prop) (Z : Finset V) :
    min 1 (∑ v ∈ Z, probAt R v (A v)) / 2 * pr (box R) ≤
      pr (fun x => box R x ∧ ∃ v ∈ Z, A v (x v)) := by
  let p v := probAt R v (A v)
  have h := prod_miss p (fun v => prob_bounds _ _ _) Z
  let s := ∑ v ∈ Z, p v
  let q := ∏ v ∈ Z, (1-p v)
  have hs : 0 ≤ s := sum_nonneg fun v _ => (prob_bounds R v (A v)).1
  have hq : 0 ≤ q := prod_nonneg fun v _ => sub_nonneg.mpr (prob_bounds R v (A v)).2
  have h' : (1+s)*q ≤ 1 := h
  have hu : min 1 s / 2 ≤ 1 - q := by
    rcases le_total q (1/2) with hq'|hq'
    · linarith only [hq',min_le_left (1:ℝ) s]
    · nlinarith only [h',mul_le_mul_of_nonneg_left hq' hs,min_le_right (1:ℝ) s]
  have he := pr_split (box R) (fun x => ∃ v ∈ Z, A v (x v))
  rw [box_miss] at he
  exact (mul_le_mul_of_nonneg_right hu (pr_nn (box R))).trans
    (by rw [sub_mul,one_mul,mul_comm q]; exact (sub_le_iff_le_add.mpr he.ge))

end Barrier
