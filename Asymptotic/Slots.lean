module
public import Asymptotic.Uniform
public import Mathlib.Data.Fintype.Perm

@[expose] public section
noncomputable section
open Finset
namespace ErdosAsymptotic.Grid

variable {β : Type*} [Fintype β] [DecidableEq β]

theorem E_precomp {Ω : Type*} [Fintype Ω] (σ : Equiv.Perm β) (f : (β → Ω) → ℝ) :
    E (fun b => f (b ∘ σ.symm)) = E f := by
  unfold E
  exact congrArg (fun r : ℝ => r / _) (Equiv.sum_comp (σ.arrowCongr (Equiv.refl Ω)) f)

theorem E_postcomp (τ : Equiv.Perm β) (f : Equiv.Perm β → ℝ) :
    E (fun σ : Equiv.Perm β => f (σ.trans τ)) = E f := by
  unfold E
  exact congrArg (fun r : ℝ => r / _) (Equiv.sum_comp ((Equiv.refl β).equivCongr τ) f)

theorem E_perm_one (x a : β) :
    E (fun σ : Equiv.Perm β => bit (σ x = a)) = 1 / (Fintype.card β : ℝ) := by
  have : Nonempty β := ⟨x⟩
  apply (eq_div_iff (by positivity)).2
  rw [mul_comm, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  calc
    _ = ∑ c : β, E (fun σ : Equiv.Perm β => bit (σ x = c)) := by
      refine sum_congr rfl fun c _ => ?_
      rw [← E_postcomp (Equiv.swap a c) (fun σ => bit (σ x = c))]
      simp only [Equiv.trans_apply, ← (Equiv.swap a c).eq_symm_apply,
        Equiv.symm_swap, Equiv.swap_apply_right]
    _ = 1 := by
      rw [← E_sum univ (fun σ : Equiv.Perm β => fun c => bit (σ x = c))]
      rw [← E_const (Ω := Equiv.Perm β) 1]
      apply congrArg E
      funext σ
      rw [sum_eq_single (σ x)]
      · exact bit_pos rfl
      · exact fun i _ hi => bit_neg hi.symm
      · simp

theorem E_perm_two_eq {x y a b : β} (hxy : x ≠ y) (hab : a ≠ b) :
    E (fun σ : Equiv.Perm β => bit (σ x = a ∧ σ y = b)) =
      1 / ((Fintype.card β : ℝ) * (Fintype.card β - 1 : ℝ)) := by
  have hk := Fintype.one_lt_card_iff.mpr ⟨x,y,hxy⟩
  have hr : (1 : ℝ) < Fintype.card β := by exact_mod_cast hk
  have hc : (((univ.erase a).card : ℕ) : ℝ) = (Fintype.card β : ℝ) - 1 := by
    rw [card_erase_of_mem (mem_univ a), card_univ, Nat.cast_sub hk.le, Nat.cast_one]
  rw [← div_div, eq_div_iff (sub_pos.mpr hr).ne', mul_comm, ← hc, ← nsmul_eq_mul,
    ← sum_const]
  calc
    _ = ∑ c ∈ univ.erase a, E (fun σ : Equiv.Perm β => bit (σ x = a ∧ σ y = c)) := by
      refine sum_congr rfl fun c h => ?_
      have hac := (mem_erase.mp h).1.symm
      rw [← E_postcomp (Equiv.swap b c) (fun σ => bit (σ x = a ∧ σ y = c))]
      simp only [Equiv.trans_apply, ← (Equiv.swap b c).eq_symm_apply,
        Equiv.symm_swap, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab hac]
    _ = _ := by
      rw [← E_sum (univ.erase a) (fun σ : Equiv.Perm β => fun c => bit (σ x = a ∧ σ y = c)),
        ← E_perm_one x a]
      apply congrArg E
      funext σ
      by_cases h : σ x = a
      · have hy : σ y ≠ a := h ▸ σ.injective.ne hxy.symm
        simp [bit, h, hy]
      · simp [bit, h]

theorem E_perm_two {x y : β} (hxy : x ≠ y) (a b : β) :
    E (fun σ : Equiv.Perm β => bit (σ x = a ∧ σ y = b)) ≤
      1 / ((Fintype.card β : ℝ) * (Fintype.card β - 1 : ℝ)) := by
  by_cases hab : a = b
  · subst b
    have hn (σ : Equiv.Perm β) : ¬(σ x = a ∧ σ y = a) :=
      fun h => σ.injective.ne hxy (h.1.trans h.2.symm)
    have hk := Fintype.one_lt_card_iff.mpr ⟨x,y,hxy⟩
    have hr : (1 : ℝ) < Fintype.card β := by exact_mod_cast hk
    simp_rw [bit_neg (hn _), E_const]
    exact div_nonneg one_pos.le (mul_nonneg (by positivity) (sub_nonneg.mpr hr.le))
  exact (E_perm_two_eq hxy hab).le

/-- Average over the original ranks first, then randomly relabel all slots together.
The same permutation acts on every group, including groups of size zero. -/
theorem E_randomize_groups {Ω ι : Type*} [Fintype Ω]
    (P : ι → Ω → Prop) [∀ i, DecidablePred (P i)]
    (F : (β → Ω) → (ι → Finset β) → ℝ) :
    E (fun b : β → Ω => F b (fun i => univ.filter (fun x => P i (b x)))) =
      E (fun b : β → Ω => E (fun σ : Equiv.Perm β =>
        F (b ∘ σ.symm) (fun i => (univ.filter (fun x => P i (b x))).image σ))) := by
  let f (b : β → Ω) := F b (fun i => univ.filter (fun x => P i (b x)))
  have he (b : β → Ω) (σ : Equiv.Perm β) (i : ι) :
      (univ.filter (fun x => P i (b x))).image σ =
        univ.filter (fun x => P i ((b ∘ σ.symm) x)) := by
    ext x
    simp [← σ.eq_symm_apply]
  simp_rw [he]
  change E f = E (fun b => E (fun σ : Equiv.Perm β => f (b ∘ σ.symm)))
  calc
    E f = E (fun σ : Equiv.Perm β => E (fun b => f (b ∘ σ.symm))) := by simp [E_precomp]
    _ = _ := by
      unfold E
      simp only [div_eq_mul_inv, ← sum_mul]
      rw [sum_comm]
      ring

end ErdosAsymptotic.Grid
