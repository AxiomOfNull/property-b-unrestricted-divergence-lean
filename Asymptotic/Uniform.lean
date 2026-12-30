module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open Finset
namespace ErdosAsymptotic.Grid
variable {α ι Ω : Type*}

def bit (P : Prop) : ℝ := by classical exact if P then 1 else 0

theorem bit_pos {P : Prop} (h : P) : bit P = 1 := by simp [bit,h]
theorem bit_neg {P : Prop} (h : ¬P) : bit P = 0 := by simp [bit,h]
theorem bit_nn (P : Prop) : 0 ≤ bit P := by unfold bit; split <;> norm_num

theorem bit_all (I : Finset ι) (P : ι → Prop) :
    bit (∀ i ∈ I, P i) = ∏ i ∈ I, bit (P i) := by
  classical
  unfold bit
  rw [prod_boole]
  split <;> simp_all

theorem bit_any (I : Finset ι) (P : ι → Prop) :
    bit (∃ i ∈ I, P i) = 1 - ∏ i ∈ I, bit (¬ P i) := by
  rw [← bit_all]
  by_cases h : ∃ i ∈ I, P i
  · obtain ⟨i, hi, hp⟩ := h
    rw [bit_pos (show ∃ i ∈ I, P i from ⟨i,hi,hp⟩),
        bit_neg (fun hn => hn i hi hp), sub_zero]
  · rw [bit_neg h, bit_pos (fun i hi hp => h ⟨i,hi,hp⟩), sub_self]

variable [Fintype Ω]

def E (f : Ω → ℝ) : ℝ := (∑ t, f t) / Fintype.card Ω

theorem E_mono {f g : Ω → ℝ} (h : ∀ t, f t ≤ g t) : E f ≤ E g :=
  div_le_div_of_nonneg_right (sum_le_sum fun t _ => h t) (by positivity)

theorem E_sub (f g : Ω → ℝ) : E (fun t => f t - g t) = E f - E g := by
  rw [E, sum_sub_distrib, sub_div]; rfl

theorem E_sum (I : Finset ι) (F : Ω → ι → ℝ) :
    E (fun t => ∑ i ∈ I, F t i) = ∑ i ∈ I, E (fun t => F t i) := by
  unfold E
  rw [sum_comm]
  simp_rw [div_eq_mul_inv, sum_mul]

theorem E_nn {f : Ω → ℝ} (h : ∀ t, 0 ≤ f t) : 0 ≤ E f :=
  div_nonneg (sum_nonneg fun t _ => h t) (by positivity)

@[simp] theorem E_const [Nonempty Ω] (c : ℝ) : E (fun _ : Ω => c) = c := by
  have h : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  simp [E, nsmul_eq_mul, mul_comm _ c, h]

theorem union_bound {P : Ω → Prop} {I : Finset ι} {Q : ι → Ω → Prop}
    (h : ∀ t, P t → ∃ i ∈ I, Q i t) :
    E (fun t => bit (P t)) ≤ ∑ i ∈ I, E (fun t => bit (Q i t)) := by
  rw [← E_sum I (fun t i => bit (Q i t))]
  apply E_mono
  intro t
  by_cases hp : P t
  · obtain ⟨i,hi,hq⟩ := h t hp
    rw [bit_pos hp, ← bit_pos hq]
    exact single_le_sum (f := fun i => bit (Q i t)) (fun i _ => bit_nn _) hi
  · rw [bit_neg hp]
    exact sum_nonneg fun _ _ => bit_nn _

variable [Fintype α] [DecidableEq α]

theorem E_prod (F : α → Ω → ℝ) :
    E (fun t : α → Ω => ∏ x, F x (t x)) = ∏ x, E (F x) := by
  unfold E
  rw [← Fintype.prod_sum F, prod_div_distrib, prod_const, card_univ, Fintype.card_fun,
    Nat.cast_pow]

theorem independent_blocks [Nonempty Ω] (I : Finset ι) (D : ι → Finset α)
    (hd : Pairwise (fun i j => Disjoint (D i) (D j))) (g : ι → Ω → ℝ) :
    E (fun t : α → Ω => ∏ i ∈ I, ∏ x ∈ D i, g i (t x)) =
      ∏ i ∈ I, (E (g i))^(D i).card := by
  classical
  let F (x : α) (w : Ω) := ∏ i ∈ I, if x ∈ D i then g i w else 1
  have ha (t : α → Ω) : (∏ i ∈ I, ∏ x ∈ D i, g i (t x)) = ∏ x, F x (t x) := by
    unfold F
    rw [prod_comm (s := univ)]
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_filter]
    simp
  have hx (x : α) : E (F x) = ∏ i ∈ I, if x ∈ D i then E (g i) else 1 := by
    by_cases h : ∃ i ∈ I, x ∈ D i
    · obtain ⟨i,hi,hx⟩ := h
      have hn (j : ι) (hj : j ≠ i) : x ∉ D j :=
        fun hh => disjoint_left.mp (hd hj) hh hx
      have he : F x = g i := by
        funext w
        unfold F
        rw [prod_eq_single_of_mem i hi (fun j _ hj => by simp [hn j hj]), ite_eq_left hx]
      rw [he, prod_eq_single_of_mem i hi (fun j _ hj => by simp [hn j hj]), ite_eq_left hx]
    · have hn (i : ι) (hi : i ∈ I) : x ∉ D i := fun hh => h ⟨i,hi,hh⟩
      have he : F x = fun _ => 1 := by
        funext w
        exact prod_eq_one fun i hi => by simp [hn i hi]
      rw [he, E_const]
      exact (prod_eq_one fun i hi => by simp [hn i hi]).symm
  simp_rw [ha]
  rw [E_prod F]
  simp_rw [hx]
  rw [prod_comm]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_filter]
  simp

/-- Simultaneous hits in disjoint blocks via mixed products. -/
theorem hits [Nonempty Ω] (I : Finset ι) (D : ι → Finset α)
    (hd : Pairwise (fun i j => Disjoint (D i) (D j))) (P : Ω → Prop) :
    E (fun t : α → Ω => bit (∀ i ∈ I, ∃ x ∈ D i, P (t x))) =
      ∏ i ∈ I, (1 - (1-E (fun w => bit (P w)))^(D i).card) := by
  classical
  let f (i : ι) (t : α → Ω) := ∏ x ∈ D i, bit (¬ P (t x))
  let p := E (fun w => bit (P w))
  let q (i : ι) := (1-p)^(D i).card
  have hn : E (fun w => bit (¬ P w)) = 1 - p := by
    have he : (fun w => bit (¬ P w)) = fun w => 1 - bit (P w) := by
      funext w
      by_cases h : P w <;> simp [bit,h]
    rw [he, E_sub, E_const]
  have mixed (A B : Finset ι) (hab : Disjoint A B) :
      E (fun t => (∏ i ∈ A, (1-f i t)) * ∏ i ∈ B, f i t) =
        (∏ i ∈ A, (1-q i)) * ∏ i ∈ B, q i := by
    induction A using Finset.induction_on generalizing B with
    | empty =>
      simp only [prod_empty, one_mul]
      have h := independent_blocks B D hd (fun _ w => bit (¬ P w))
      simp only [hn] at h
      exact h
    | @insert i A hi ih =>
      obtain ⟨hiB,hAB⟩ := disjoint_insert_left.mp hab
      have hAB' : Disjoint A (insert i B) := disjoint_insert_right.mpr ⟨hi,hAB⟩
      have he (t : α → Ω) : (∏ j ∈ insert i A, (1-f j t)) * ∏ j ∈ B, f j t =
          (∏ j ∈ A, (1-f j t)) * (∏ j ∈ B, f j t) -
          (∏ j ∈ A, (1-f j t)) * ∏ j ∈ insert i B, f j t := by
        rw [prod_insert hi, prod_insert hiB]; ring
      simp_rw [he]
      rw [E_sub, ih B hAB, ih _ hAB', prod_insert hi, prod_insert hiB]
      ring
  have hi := mixed I ∅ (disjoint_empty_right _)
  simp only [prod_empty, mul_one] at hi
  simp_rw [bit_all, bit_any]
  exact hi

end ErdosAsymptotic.Grid
