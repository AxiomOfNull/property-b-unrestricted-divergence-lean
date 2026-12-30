import Barrier.Anchor
noncomputable section
namespace Barrier.Plant.Frame.Chosen
open Finset Real Series ErdosAsymptotic.Grid Product
variable {V R Y C : Type} [Fintype V] [DecidableEq V] [Fintype Y] [Fintype C] [Fintype R]
  {g : Frame V R Y C} {a K α n u δ D η : ℝ}

def energy (T : Finset R) (w : R → ℝ) (E : R → Finset V) (a : ℝ) :=
  ∑ i ∈ T, w i * ∑ j ∈ T, w j * exp (a*Array.common E (i,j))

theorem anchored (h : g.Chosen a K α n u δ) (E : R → Finset V)
    (he : energy g.T g.w E a ≤ K) :
    SelfBound (h.π.joint h.ν) (anchor (fun _ => E)) a (factor δ u ^ 2*K) := by
  let ν := h.π.joint h.ν
  let f i j := exp (a*Array.common E (i,j))
  let F i := ν.avg (fun z => f i z.2)
  have hh (i) : F i ≤ factor δ u * ∑ j ∈ g.T, g.w j * f i j :=
    h.dominated (f i) (fun _ => (exp_pos _).le)
  have hf : 0 ≤ factor δ u := by have := h.hd; unfold factor; positivity
  rw [SelfBound,Law.pair_avg]
  refine (h.dominated F (fun i => ν.nonneg fun _ => (exp_pos _).le)).trans ?_
  rw [sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hf
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he hf)
  rw [energy,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hh i) (h.prior i hi)

theorem marg (h : g.Chosen a K α n u δ) (E : R → Finset V)
    (he : ∀ v, ∑ i ∈ g.T, g.w i * bit (v ∈ E i) ≤ K*D/n) (v : V) :
    Array.marginal (h.π.joint h.ν) (anchor (fun _ => E)) v ≤ factor δ u*K*D/n := by
  have hf : 0 ≤ factor δ u := by have := h.hd; unfold factor; positivity
  refine (h.dominated (fun i => bit (v ∈ E i)) (fun _ => bit_nn _)).trans ?_
  rw [mul_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (he v) hf

theorem overlaps (h : g.Chosen a K α n u δ) (Q : C → R → Prop)
    (he : (∑ i ∈ g.T, g.w i * prob g.μ (fun c => Q c i)) ≤ K*η) :
    h.π.avg (fun y => g.μ.avg (fun c => (h.ν y).avg (fun i => bit (Q c i)))) ≤
    factor δ u*K*η := by
  have hf : 0 ≤ factor δ u := by have := h.hd; unfold factor; positivity
  have hh := (h.dominated (fun i => prob g.μ (fun c => Q c i))
    (fun _ => g.μ.nonneg fun _ => bit_nn _)).trans (mul_le_mul_of_nonneg_left he hf)
  rw [Law.joint_avg,← mul_assoc] at hh
  refine le_trans ?_ hh
  refine h.π.mono fun y => ?_
  exact (g.μ.commute (h.ν y) (fun c i => bit (Q c i))).le

end Barrier.Plant.Frame.Chosen
