module
public import Asymptotic.PairCount
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ErdosAsymptotic.Grid
open Finset Late

variable {α : Type*} [Fintype α] [DecidableEq α] {c w : ℕ}

/-- The contribution of one possible exceptional label is the difference
between the all-early probabilities with and without that label. -/
theorem low_one (S : Finset α) (hc : 0 < c) (hw : c ≤ w) :
    E (fun t : α → Fin w => bit (low t c 1 S)) ≤
      ((c:ℝ)/w)^S.card * (1 + S.card * ((w:ℝ)-c)/c) := by
  have h₀ := hc.trans_le hw
  have : NeZero w := ⟨h₀.ne'⟩
  let A := fun (U : Finset α) (t : α → Fin w) => bit (∀ x ∈ U, tick (t x) ≤ c)
  have hA (U : Finset α) : E (A U) = ((c:ℝ)/w)^U.card := all_by U c hw
  have hpt (t : α → Fin w) :
      bit (low t c 1 S) ≤ A S t + ∑ x ∈ S, (A (S.erase x) t - A S t) := by
    have hn (x : α) (_ : x ∈ S) : 0 ≤ A (S.erase x) t - A S t :=
      sub_nonneg.mpr (bit_le (fun h y hy => h y (mem_of_mem_erase hy)))
    by_cases h : low t c 1 S
    · rw [bit_pos h]
      by_cases he : ∀ x ∈ S, tick (t x) ≤ c
      · exact (show A S t = 1 from bit_pos he).symm.trans_le
          (le_add_of_nonneg_right (sum_nonneg hn))
      push Not at he
      obtain ⟨x,hx,hl⟩ := he
      have hx' : x ∈ above t c S := mem_filter.mpr ⟨hx,hl⟩
      have hrest : ∀ y ∈ S.erase x, tick (t y) ≤ c := by
        intro y hy
        apply le_of_not_gt
        intro hgt
        exact (mem_erase.mp hy).1 (card_le_one.mp h y
          (mem_filter.mpr ⟨mem_of_mem_erase hy,hgt⟩) x hx')
      have h₁ : A (S.erase x) t = 1 := bit_pos hrest
      have h₂ := single_le_sum hn hx
      rw [h₁] at h₂
      linarith
    · rw [bit_neg h]
      exact add_nonneg (bit_nn _) (sum_nonneg hn)
  refine (E_mono hpt).trans ?_
  rw [E_add, E_sum S (fun t x => A (S.erase x) t - A S t)]
  have hex (x : α) (hx : x ∈ S) :
      E (fun t => A (S.erase x) t - A S t) = ((c:ℝ)/w)^S.card * (((w:ℝ)-c)/c) := by
    rw [E_sub, hA, hA, ← card_erase_add_one hx, pow_succ]
    field_simp
  rw [sum_congr rfl hex, sum_const, nsmul_eq_mul, hA]
  exact le_of_eq (by ring)

theorem low_one_uniform (S : Finset α) (hc : 0 < c) (hw : c ≤ w) {k j : ℝ}
    (hl : k-1-k/j ≤ S.card) (hu : (S.card : ℝ) ≤ 2*k) :
    E (fun t : α → Fin w => bit (low t c 1 S)) ≤
      Real.exp (-((w:ℝ)-c)/w * (k-1-k/j)) * (1+2*k*((w:ℝ)-c)/c) := by
  have h₀ := hc.trans_le hw
  have hd : 0 ≤ (w:ℝ)-c := sub_nonneg.mpr (by exact_mod_cast hw)
  have hp : (c:ℝ)/w ≤ Real.exp (-((w:ℝ)-c)/w) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    exact le_of_eq (by field_simp; ring)
  refine (low_one S hc hw).trans (mul_le_mul ?_ ?_ (by positivity) (Real.exp_pos _).le)
  · refine (pow_le_pow_left₀ (by positivity) hp S.card).trans ?_
    rw [← Real.exp_natCast_mul, mul_comm (S.card : ℝ)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hl
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) (by positivity)))
  exact add_le_add (le_refl _) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu hd) (by positivity))

end ErdosAsymptotic.Grid
