import Barrier.Clip

noncomputable section
namespace Barrier.Sign
open Finset ErdosAsymptotic.Grid Real
open scoped Classical
variable {V I X : Type} [Fintype V] [DecidableEq V] [Fintype X]

variable {U : Type} [Fintype U] [Nonempty U]
theorem clip_atom (L : ℕ) (τ : V → U → ℕ) (y : V → Fin (L+2)) :
    pr (fun x => readout L τ x = y) =
      ∏ v, pr (fun u => stop L (τ v u) = y v) := by
  rw [← all_pr univ (fun v u => stop L (τ v u) = y v)]
  exact pr_congr fun x => by simp [readout,funext_iff]

theorem clip_sum (L : ℕ) (τ : V → U → ℕ) (P : (V → Fin (L+2)) → Prop) :
    pr (fun x => P (readout L τ x)) =
      ∑ y, bit (P y)*pr (fun x => readout L τ x = y) := by
  unfold pr
  simp_rw [← Plant.factor]
  rw [← E_sum univ (fun x y => bit (P y)*bit (readout L τ x = y))]
  congr 1
  funext x
  rw [sum_eq_single (readout L τ x)]
  · rw [bit_pos rfl,mul_one]
  · intro y _ h; rw [bit_neg (Ne.symm h),mul_zero]
  exact fun h => (h (mem_univ _)).elim

theorem mixture (L : ℕ) (τ : V → U → ℕ) (g : V → Bool → U → ℕ)
    (hc : ∀ v, ∀ k ≤ L, E (fun a => pr (fun x => g v a x ≤ k)) = pr (fun x => τ v x ≤ k))
    (P : (V → Fin (L+2)) → Prop) :
    pr (fun x => P (readout L τ x)) =
      E (fun a : V → Bool => pr (fun x => P (readout L (fun v => g v (a v)) x))) := by
  simp_rw [clip_sum,clip_atom]
  rw [E_sum univ (fun (a : V → Bool) (y : V → Fin (L+2)) =>
    bit (P y)*∏ v, pr (fun u => stop L (g v (a v) u) = y v))]
  refine sum_congr rfl fun y _ => ?_
  rw [Plant.factor,E_prod (fun v b => pr (fun u => stop L (g v b u) = y v))]
  exact congrArg (_ * ·) (prod_congr rfl fun v _ => (avg_clip _ _ (hc v) _).symm)

end Barrier.Sign
