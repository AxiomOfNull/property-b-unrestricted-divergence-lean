import Barrier.FullScreen

noncomputable section
namespace Barrier.Sign
open Finset ErdosAsymptotic.Grid Real
open scoped Classical
variable {V I X : Type} [Fintype V] [DecidableEq V] [Fintype X]

theorem exp_half {x : ℝ} (hx : x ≤ 1/2) : exp x ≤ 1+x+2*x^2 := by
  apply le_of_mul_le_mul_left _ (exp_pos (-x))
  rw [← exp_add,neg_add_cancel,exp_zero]
  have ha : 0 ≤ 1+x+2*x^2 := by nlinarith [sq_nonneg (x+1/2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) ha)
  linarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx)]

def drift (b h : ℝ) (z : Bool) := -h*(b*sign z)/(1+b*sign z)

theorem linear_charge {x u b h : ℝ} (hx : |x| ≤ 1/100) (hh : |h| ≤ 1)
    (hb : |b| ≤ 49/50) (hu : |u| = |b|) :
    (1+u)*exp (x*(-h*u/(1+u))) ≤ 1+u-x*h*u+100*x^2*b^2 := by
  have h₀ : |u| ≤ 49/50 := hu.trans_le hb
  have hp : 1/50 ≤ 1+u := by linarith only [(abs_le.mp h₀).1]
  have hp' : 0 < 1+u := by linarith only [hp]
  have he : x*(-h*u/(1+u)) ≤ 1/2 := by
    rw [← mul_div_assoc,div_le_iff₀ hp']
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_neg]
    have h₁ := mul_le_mul hh h₀ (abs_nonneg _) zero_le_one
    linarith only [hp,mul_le_mul hx h₁ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (by norm_num : (0:ℝ) ≤ 1/100)]
  refine (mul_le_mul_of_nonneg_left (exp_half he) hp'.le).trans ?_
  have hu' : u^2 = b^2 := by rw [← sq_abs u,hu,sq_abs]
  have hh' : h^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg h) hh 2
  have ht : 2*h^2 ≤ 100*(1+u) := by linarith only [hp,hh']
  have ht' := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ x^2*b^2)
  field_simp
  simp only [hu']
  linarith only [ht']

theorem mgf {x b h : ℝ} (hx : |x| ≤ 1/100) (hh : |h| ≤ 1)
    (hb : |b| ≤ 49/50) :
    E (fun z => (1+b*sign z)*exp (x*drift b h z)) ≤ exp (100*x^2*b^2) := by
  have he := E_mono (Ω:=Bool) fun z => linear_charge hx hh hb
    (u:=b*sign z) (by cases z <;> simp [sign])
  refine he.trans (le_trans ?_ (add_one_le_exp _))
  simp only [E,Fintype.sum_bool,Fintype.card_bool,sign,ite_true,Bool.false_eq_true,
    ite_false,Nat.cast_ofNat]
  exact le_of_eq (by ring)

end Barrier.Sign
