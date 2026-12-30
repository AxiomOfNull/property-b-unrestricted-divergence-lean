import Barrier.MaskTilt

noncomputable section
namespace Barrier.Triples
open Finset ErdosAsymptotic.Grid Plant
open scoped Classical
variable {V I Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]

variable {U : Type} [Fintype U] [Nonempty U]
variable (R A B : V → U → Prop) (K Z : Finset V) (z : ℝ)

def hits (Z : Finset V) := ∑ v ∈ Z, probAt R v (B v)

theorem tilted_joint (hz : 0 < z) (hz' : z ≤ 1) {H : ℝ}
    (hc : Real.exp ((1-z)*((K.card:ℝ)-hits R B Z)) ≤ z*H) :
    pr (fun x => box R x ∧ aloneLow B Z x ∧ ∀ v ∈ K, A v (x v)) ≤
      H * pr (box R) * ∏ v ∈ K, probAt R v (A v) := by
  apply le_of_mul_le_mul_left _ hz
  have he := E_mono (tilt_lower R A B K Z z hz hz')
  rw [Plant.factor, E_prod (tilt R A B K Z z)] at he
  refine he.trans ((prod_le_prod₀ (fun v _ => E_nn (tilt_nn R A B K Z z hz v))
    (fun v _ => tilt_bound R A B K Z z hz hz' v)).trans ?_)
  rw [prod_mul_distrib,prod_mul_distrib,← prod_filter,filter_mem_eq_inter,
    univ_inter,← Real.exp_sum,← mul_sum,sum_sub_distrib]
  have h₁ : ∑ v, bit (v ∈ K) = (K.card:ℝ) := by
    have ha := sum_filter (s:=univ) (fun v => v ∈ K) (fun _ => (1:ℝ))
    refine Eq.trans ?_ (ha.symm.trans (by simp))
    exact sum_congr rfl fun v _ => by by_cases hv : v ∈ K <;> simp [hv,bit]
  have h₂ : ∑ v, bit (v ∈ Z)*probAt R v (B v) = hits R B Z := by
    simp only [bit,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,hits]
  rw [h₁,h₂,← box_prod]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc
    (prod_nonneg fun _ _ => (prob_bounds _ _ _).1)) (pr_nn _)).trans_eq ?_
  ring

def Discount (H : ℝ) := ∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧
    Real.exp ((1-z)*(2-hits R B Z)) ≤ z*H

theorem full_discount : Discount R B Z 1 := by
  exact ⟨1,one_pos,le_rfl,by simp⟩

theorem limited {H : ℝ} (h : Discount R B Z H) (hk : K.card ≤ 2)
    (f : V → ℝ) (ha : ∀ v, probAt R v (A v) ≤ f v) :
    pr (fun x => box R x ∧ aloneLow B Z x ∧ ∀ v ∈ K, A v (x v)) ≤
      H * pr (box R) * ∏ v ∈ K, f v := by
  obtain ⟨w,hp,hw,hd⟩ := h
  have hh : 0 < H := pos_of_mul_pos_right ((Real.exp_pos _).trans_le hd) hp.le
  refine (tilted_joint R A B K Z w hp hw (le_trans ?_ hd)).trans
    (mul_le_mul_of_nonneg_left
      (prod_le_prod₀ (fun _ _ => (prob_bounds _ _ _).1) (fun v _ => ha v))
      (mul_nonneg hh.le (pr_nn _)))
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (sub_le_sub (by exact_mod_cast hk) le_rfl) (sub_nonneg.mpr hw))

end Barrier.Triples
