import Barrier.Double

noncomputable section
namespace Barrier.ShortCut
open Finset ErdosAsymptotic.Grid Real Plant
open scoped Classical
variable {V I C : Type} [DecidableEq V] [Fintype V] [Fintype C]

open Rows
variable {D L t s : ℕ} [NeZero D] (M : System V (Fin D) I) {a n : ℝ}

theorem charge_key {Y : Type} [Fintype Y] (S : V → Prop) (f : (V → Fin D) → Y)
    (P : (V → Fin D) → Prop) (Q : Y → (V → Fin D) → Prop) (g : Y → ℝ)
    (he : ∀ x y, (∀ v, S v → x v = y v) → f x = f y)
    (hi : ∀ z, Reads (fun v => ¬ S v) (Q z))
    (hc : ∀ x, P x → Q (f x) x) (hb : ∀ x, pr (Q (f x)) ≤ g (f x)) :
    pr P ≤ E (fun x => g (f x)) := by
  let K := univ.image f
  have hsum (x : V → Fin D) : g (f x) = ∑ z ∈ K, bit (f x = z)*g z := by
    rw [sum_eq_single_of_mem (f x) (mem_image_of_mem f (mem_univ x)),bit_pos rfl,one_mul]
    exact fun z _ h => by rw [bit_neg h.symm,zero_mul]
  rw [← fiber_sum f P,show (fun x => g (f x)) = _ from funext hsum,
    E_sum K (fun x z => bit (f x = z)*g z)]
  refine sum_le_sum fun z hz => ?_
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  let W y := f y = f x
  have hw : Reads S W := fun u v h => by unfold W;rw [he u v h]
  refine (pr_mono (B:=fun y => W y ∧ Q (f x) y) ?_).trans ?_
  · rintro y ⟨hy,hp⟩
    exact ⟨hy,hy ▸ hc y hp⟩
  rw [separate hw (hi _)]
  refine (mul_le_mul_of_nonneg_left (hb x) (pr_nn W)).trans_eq ?_
  simp only [pr,E,W,sum_mul,div_mul_eq_mul_div]

end Barrier.ShortCut
