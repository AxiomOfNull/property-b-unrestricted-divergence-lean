module
public import Asymptotic.Prefix
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Discrete replacement of the derivative step. One-coordinate deletions are
a subfamily of the possible thinning outcomes. The grid can be as fine as needed. -/
noncomputable section
open Finset
namespace ErdosAsymptotic.Prefix
variable {α : Type*} [DecidableEq α]

def loss (F : Finset α → ℝ) (S : Finset α) :=
  ∑ x ∈ S, (F S - F (S.erase x))

theorem loss_nonneg {F : Finset α → ℝ} (hm : Monotone F) (S : Finset α) :
    0 ≤ loss F S :=
  sum_nonneg fun _ _ => sub_nonneg.mpr (hm (erase_subset _ _))

/-- The terms with exactly one missing bit already pay for the loss. -/
theorem one_deletion {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (S : Finset α) {F : Finset α → ℝ} (hm : Monotone F) :
    r^S.card * (1-r) * loss F S ≤ F S - avg r S F := by
  let D := fun T : Finset α => weight r S T * (F S - F T)
  have he : F S - avg r S F = ∑ T ∈ S.powerset, D T := by
    unfold D
    simp_rw [mul_sub, sum_sub_distrib]
    exact congrArg (fun a => a - avg r S F) (avg_const r S (F S)).symm
  rw [he]
  have hi : Set.InjOn (fun x => S.erase x) (↑S : Set α) := by
    intro x hx y hy heq
    change S.erase x = S.erase y at heq
    by_contra hne
    have hmem : x ∈ S.erase y := mem_erase.mpr ⟨hne, hx⟩
    rw [← heq] at hmem
    exact notMem_erase x S hmem
  calc
    _ ≤ ∑ T ∈ S.image (fun x => S.erase x), D T := by
      rw [sum_image hi, loss, mul_sum]
      refine sum_le_sum fun x hx => ?_
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (hm (erase_subset x S)))
      unfold weight
      have ha := card_erase_add_one hx
      rw [show S.card - (S.erase x).card = 1 by omega, pow_one]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hr hr' (by omega)) (by linarith)
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro T hT
        obtain ⟨x, _, rfl⟩ := mem_image.mp hT
        exact mem_powerset.mpr (erase_subset _ _)
      · intro T hT _
        exact mul_nonneg (mul_nonneg (pow_nonneg hr _) (pow_nonneg (sub_nonneg.mpr hr') _))
          (sub_nonneg.mpr (hm (mem_powerset.mp hT)))

omit [DecidableEq α] in
theorem avg_sub (p : ℝ) (V : Finset α) (F G : Finset α → ℝ) :
    avg p V (fun S => F S - G S) = avg p V F - avg p V G := by
  unfold avg
  simp_rw [mul_sub, sum_sub_distrib]

omit [DecidableEq α] in
theorem avg_scale (p a : ℝ) (V : Finset α) (F : Finset α → ℝ) :
    avg p V (fun S => a * F S) = a * avg p V F := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

/-- One step of the prefix clock. Only the current rank m must be
large relative to the number of outside coordinates. -/
theorem grid_step (V : Finset α) {F : Finset α → ℝ} (hm : Monotone F)
    {N m : ℝ} (hm1 : 1 ≤ m) (hmV : 2*(V.card : ℝ) ≤ m) (hmN : m ≤ N) :
    avg (m/N) V (loss F) ≤
      2*N*(avg (m/N) V F - avg ((m-1)/N) V F) := by
  have hm0 : 0 < m := by linarith
  have hN : 0 < N := hm0.trans_le hmN
  let r := (m-1)/m
  have hr : 0 ≤ r := div_nonneg (by linarith) hm0.le
  have hr' : r ≤ 1 := (div_le_one hm0).mpr (by linarith)
  have hprod : m/N * r = (m-1)/N := by unfold r; field_simp
  rw [← hprod, ← thin, ← avg_sub, ← avg_scale]
  refine avg_mono (by positivity) ((div_le_one hN).mpr hmN) fun S hS => ?_
  have hcard : (S.card : ℝ) ≤ V.card := Nat.cast_le.mpr (card_le_card hS)
  have hpow : 1/2 ≤ r^S.card := by
    refine le_trans ?_ (one_add_mul_sub_le_pow (by linarith : -1 ≤ r) S.card)
    have he : r - 1 = -(1/m) := by unfold r; field_simp; ring
    rw [he]
    field_simp
    linarith
  have hl := one_deletion hr hr' S hm
  have he : 1-r = 1/m := by unfold r; field_simp; ring
  have hc : 1 ≤ 2*N*(r^S.card*(1-r)) := by
    rw [he]
    field_simp
    nlinarith
  calc
    _ ≤ 2*N*(r^S.card*(1-r)) * loss F S := le_mul_of_one_le_left (loss_nonneg hm _) hc
    _ = 2*N*(r^S.card*(1-r)*loss F S) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

/-- Integrated deletion estimate, independent of both the grid size and
the number of steps, after dividing the two sides by N. -/
theorem grid_sum (V : Finset α) {F : Finset α → ℝ} (hm : Monotone F)
    (h0 : ∀ S, 0 ≤ F S) (h1 : ∀ S, F S ≤ 1)
    {N b : ℝ} (hb : 0 ≤ b) (hbV : 2*(V.card : ℝ) ≤ b)
    (n : ℕ) (hN : b+n ≤ N) (hN0 : 0 < N) :
    (∑ i ∈ range n, avg ((b+i+1)/N) V (loss F)) ≤ 2*N := by
  let g : ℕ → ℝ := fun i => avg ((b+i)/N) V F
  have hi : (∑ i ∈ range n, avg ((b+i+1)/N) V (loss F)) ≤
      ∑ i ∈ range n, 2*N * (g (i+1) - g i) := by
    refine sum_le_sum fun i hi => ?_
    have hn : (i : ℝ)+1 ≤ n := by exact_mod_cast mem_range.mp hi
    have h := grid_step V hm (N := N) (m := b+i+1) (by linarith) (by linarith) (by linarith)
    simpa [g, ← add_assoc] using h
  refine hi.trans ?_
  rw [← mul_sum, sum_range_sub]
  have hn : g n ≤ 1 :=
    (avg_mono (by positivity : 0 ≤ (b+n)/N) ((div_le_one hN0).mpr hN)
      (V := V) (F := F) (G := fun _ => 1) fun S _ => h1 S).trans_eq (avg_const _ _ _)
  have hz : 0 ≤ g 0 := by
    simp only [g, Nat.cast_zero, add_zero]
    exact (avg_const (b/N) V 0).symm.trans_le (avg_mono (by positivity)
      ((div_le_one hN0).mpr (by linarith)) fun S _ => h0 S)
  exact mul_le_of_le_one_right (by positivity) (by linarith)

end ErdosAsymptotic.Prefix
