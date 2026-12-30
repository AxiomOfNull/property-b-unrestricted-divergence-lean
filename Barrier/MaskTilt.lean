import Barrier.LabelDraw

noncomputable section
namespace Barrier.Triples
open Finset ErdosAsymptotic.Grid Plant
open scoped Classical
variable {V I Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]

variable {U : Type} [Fintype U] [Nonempty U]
variable (R A B : V → U → Prop) (K Z : Finset V) (z : ℝ)

def tilt (v : V) (u : U) :=
  bit (R v u) * (if v ∈ K then bit (A v u) else
    if v ∈ Z then 1 - (1-z)*bit (B v u) else 1)

theorem tilt_nn (hz : 0 < z) (v : V) (u : U) : 0 ≤ tilt R A B K Z z v u := by
  refine mul_nonneg (bit_nn _) ?_
  by_cases hk : v ∈ K
  · rw [if_pos hk];exact bit_nn _
  by_cases hb : B v u <;> by_cases hv : v ∈ Z <;> simp [hk,hv,bit,hb,hz.le]

theorem tilt_bound (hz : 0 < z) (hz' : z ≤ 1) (v : V) :
    E (tilt R A B K Z z v) ≤ pr (R v) *
      ((if v ∈ K then probAt R v (A v) else 1) *
        Real.exp ((1-z)*(bit (v ∈ K) - bit (v ∈ Z)*probAt R v (B v)))) := by
  have hp := prob_bounds R v (B v)
  have hn := pr_nn (R v)
  by_cases hk : v ∈ K
  · unfold tilt
    simp only [if_pos hk,← bit_and,bit_pos hk]
    change pr (fun u => R v u ∧ A v u) ≤ pr (R v) * _
    rw [← prob_mul,← mul_assoc]
    apply le_mul_of_one_le_right (mul_nonneg hn (prob_bounds R v (A v)).1)
    apply Real.one_le_exp_iff.mpr
    apply mul_nonneg (sub_nonneg.mpr hz')
    by_cases hv : v ∈ Z <;> simp [bit,hv,hp.2]
  by_cases hv : v ∈ Z
  case neg => unfold tilt; simp [hk,hv,bit,pr]
  have he : E (tilt R A B K Z z v) = pr (R v) * (1 - (1-z)*probAt R v (B v)) := by
    have aux (u : U) : tilt R A B K Z z v u =
        bit (R v u) - (1-z)*bit (R v u ∧ B v u) := by
      simp only [tilt,hk,hv,ite_false,ite_true,bit_and];ring
    rw [show tilt R A B K Z z v = _ from funext aux,E_sub,Plant.factor,mul_sub,
      mul_one,mul_left_comm,prob_mul];rfl
  rw [he,if_neg hk,one_mul,bit_neg hk,bit_pos hv,one_mul]
  exact mul_le_mul_of_nonneg_left ((le_of_eq (by ring :
    1 - (1-z)*probAt R v (B v) = (1-z)*(0-probAt R v (B v))+1)).trans
      (Real.add_one_le_exp _)) hn

def aloneLow (x : V → U) := (Z.filter fun v => B v (x v)).card ≤ 1

theorem tilt_lower (hz : 0 < z) (hz' : z ≤ 1) (x : V → U) :
    z * bit (box R x ∧ aloneLow B Z x ∧ ∀ v ∈ K, A v (x v)) ≤
      ∏ v, tilt R A B K Z z v (x v) := by
  by_cases h : box R x ∧ aloneLow B Z x ∧ ∀ v ∈ K, A v (x v)
  case neg =>
    rw [bit_neg h,mul_zero];exact prod_nonneg fun v _ => tilt_nn _ _ _ _ _ _ hz v _
  rw [bit_pos h,mul_one]
  let W := Z.filter fun v => B v (x v)
  refine le_trans (b:=∏ v, if v ∈ W then z else 1) ?_ ?_
  · rw [← prod_filter,filter_mem_eq_inter,univ_inter,prod_const]
    have hw : W.card ≤ 1 := h.2.1
    rcases Nat.eq_zero_or_pos W.card with h₀|h₀
    · simpa [h₀] using hz'
    rw [show W.card = 1 by omega,pow_one]
  apply prod_le_prod₀ (fun _ _ => by split <;> positivity)
  intro v _
  rw [tilt,bit_pos (h.1 v),one_mul]
  by_cases hk : v ∈ K
  · rw [if_pos hk,bit_pos (h.2.2 v hk)]
    split <;> [exact hz';exact le_rfl]
  by_cases hv : v ∈ Z <;> by_cases hb : B v (x v) <;> simp [W,hk,hv,hb,bit]

end Barrier.Triples
