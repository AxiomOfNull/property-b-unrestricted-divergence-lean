import Barrier.PairPrice

noncomputable section
namespace Barrier.ShortCut
open Finset ErdosAsymptotic.Grid Real Plant
open scoped Classical
variable {V I C : Type} [DecidableEq V] [Fintype V] [Fintype C]

variable (T : Finset I) (E : I → Finset V) (r : V → ℝ)
    (w : C → ℝ) (F : C → Finset V) {a B n : ℝ}

def pressure (a n : ℝ) (S : Finset V) :=
  mass w (fun i => Contacts T E S (F i) a n)

theorem pressure_bound (hn : 0 < n) (ha : 0 < a) (ht : 2 ≤ a*n) (hb : 0 ≤ B)
    (hr : ∀ v, 1 ≤ r v) (hs : ∀ i ∈ T, ((E i).card:ℝ) ≤ n)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i ≤ 1)
    (pair : ∀ v u, v ≠ u → mass w (fun i => v ∈ F i ∧ u ∈ F i) ≤ B/n^2)
    (S : Finset V) :
    pressure T E w F a n S * n^2 ≤ factor a B * expenses T E r S (n^2) := by
  by_cases h : ∃ i, Contacts T E S (F i) a n
  · obtain ⟨i,hi⟩ := h
    have hne : (ready T E S).Nonempty :=
      card_pos.mp (by exact_mod_cast (mul_pos ha hn).trans_le (Plant.labels _ _ _ hi).2)
    have hf := floor_cost T E r S hr (sq_pos_of_pos hn) (by linarith only [ht] : 1 < a*n) hi
    refine pair_price T E r S hn ha hb hr hs hne hf ((mass_le _ _ hw).trans hw') ?_
    exact mass_pairs w F (spanSet T E S) _ ht (div_nonneg hb (sq_nonneg n)) hw
      (fun i hh => by rw [inter_comm];exact (Plant.labels T E S hh).1) pair
  have hu : pressure T E w F a n S = 0 :=
    sum_eq_zero fun i _ => by rw [bit_neg (fun hh => h ⟨i,hh⟩),mul_zero]
  rw [hu,zero_mul]
  exact mul_nonneg (factor_nn _ _) (Plant.nonneg T E r S
    (fun v => zero_le_one.trans (hr v)) (sq_pos_of_pos hn))

theorem pressure_paid {Y : Type} [Fintype Y] (s : Y → Finset V) (ρ : Y → ℝ) (p : I → ℝ)
    (hρ : ∀ y, 0 ≤ ρ y) (hpay : Paid T E r s ρ p n)
    (hn : 0 < n) (ha : 0 < a) (ht : 2 ≤ a*n) (hb : 0 ≤ B)
    (hr : ∀ v, 1 ≤ r v) (hs : ∀ i ∈ T, ((E i).card:ℝ) ≤ n)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i ≤ 1)
    (pair : ∀ v u, v ≠ u → mass w (fun i => v ∈ F i ∧ u ∈ F i) ≤ B/n^2) :
    ∑ y, ρ y * pressure T E w F a n (s y) ≤ factor a B * ∑ i ∈ T, p i := by
  have hp := sq_pos_of_pos hn
  have hh : ∑ y, ρ y * expenses T E r (s y) (n^2) ≤ n^2 * ∑ i ∈ T, p i := by
    have he (y) : expenses T E r (s y) (n^2) =
        ∑ i ∈ T, bit (E i ⊆ s y)*bill T E r (n^2) (s y) i := by
      simp [expenses,ready,sum_filter,bit]
    simp_rw [he,mul_sum]
    rw [sum_comm]
    exact sum_le_sum (hpay _ hp)
  apply le_of_mul_le_mul_right _ hp
  rw [sum_mul]
  calc
    _ ≤ ∑ y, factor a B * (ρ y * expenses T E r (s y) (n^2)) := by
      refine sum_le_sum fun y _ => ?_
      rw [mul_assoc,mul_left_comm (factor a B)]
      exact mul_le_mul_of_nonneg_left
        (pressure_bound T E r w F hn ha ht hb hr hs hw hw' pair _) (hρ y)
    _ ≤ _ := by rw [← mul_sum,mul_assoc,mul_comm _ (n^2)];exact mul_le_mul_of_nonneg_left hh (factor_nn _ _)

end Barrier.ShortCut
