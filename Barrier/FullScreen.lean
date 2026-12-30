import Barrier.Crossed
import Barrier.Record
noncomputable section
namespace Barrier.Sign
open Finset ErdosAsymptotic.Grid Real
open scoped Classical
variable {V I X : Type} [Fintype V] [DecidableEq V] [Fintype X]

structure Full (r : I → V → ℝ) (s : Screen I X (kernel r univ)) (z : X → V → Bool) : Prop where
  density : ∀ i x, s.L i x = ∏ v, (1+r i v*sign (z x v))
  uniform : ∀ f : (V → Bool) → ℝ, s.μ.avg (fun x => f (z x)) = E f

theorem full_cube (r : I → V → ℝ) (hr : ∀ i v, (r i v)^2 ≤ 1) :
    ∃ (X : Type) (_ : Fintype X) (s : Screen I X (kernel r univ)) (z : X → V → Bool),
      Full r s z := by
  obtain ⟨X,inst,s,z,hl,hm,hc,hz⟩ := cube r hr univ
  refine ⟨X,inst,s,z,hl,fun f => ?_⟩
  have he : Fintype.card X = Fintype.card (V → Bool) := by
    rw [hc,Fintype.card_fun,card_univ,Fintype.card_bool]
  have hi : Function.Injective z :=
    fun x y h => hz x y (fun v _ => congrFun h v)
  let e := Equiv.ofBijective z ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,he⟩)
  have hu (x : X) : s.μ.p x = (Fintype.card (V → Bool):ℝ)⁻¹ := by
    rw [hm,← he,hc,Nat.cast_pow];push_cast; simp
  unfold Law.avg E
  simp_rw [hu]
  rw [← mul_sum,mul_comm,← div_eq_mul_inv,← Equiv.sum_comp e];rfl

variable {r : I → V → ℝ} {s : Screen I X (kernel r univ)} {z : X → V → Bool}
theorem Full.change (h : Full r s z) (i : I) (f : (V → Bool) → ℝ) :
    (s.p i).avg (fun x => f (z x)) =
      E (fun a => (∏ v, (1+r i v*sign (a v))) * f a) := by
  rw [← h.uniform]
  simp only [Law.avg,s.density,h.density,mul_assoc]

theorem Full.moment (h : Full r s z) (i : I) (f : V → Bool → ℝ) :
    (s.p i).avg (fun x => ∏ v, f v (z x v)) =
      ∏ v, E (fun a => (1+r i v*sign a)*f v a) := by
  rw [h.change i (fun a => ∏ v, f v (a v))]
  simp only [← prod_mul_distrib]
  exact E_prod (fun v a => (1+r i v*sign a)*f v a)

end Barrier.Sign
