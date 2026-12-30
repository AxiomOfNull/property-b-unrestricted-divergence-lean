import Barrier.Selection

noncomputable section
namespace Barrier.Rows
open Finset ErdosAsymptotic.Grid
open scoped Classical
variable {V R ι : Type} [Fintype V] [DecidableEq V] {D : ℕ} [NeZero D]
    (M : System V (Fin D) R) (F : Finset V)

open Triples Plant
variable {r b : V → ℕ} {n Q H e : ℝ} {L : ℕ} {hn : 0 < velocity r F}

open ErdosAsymptotic.Colour
variable {s t u j : ℕ}

def peelEquiv : ((ι → V) × V) ≃ (Option ι → V) where
  toFun z := prepend z.1 z.2
  invFun a := (a ∘ some,a none)
  left_inv _ := rfl
  right_inv a := by funext i;cases i <;> rfl

theorem peel_avg [Fintype ι] [DecidableEq ι] (q : Law V) (P : (Option ι → V) → ℝ) :
    (q.iid (Option ι)).avg P =
      (q.iid ι).avg (fun a => q.avg (fun v => P (prepend a v))) := by
  unfold Law.avg
  rw [← Equiv.sum_comp peelEquiv,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  change (∏ i : Option ι, q.p (prepend a v i)) * P (prepend a v) =
    (∏ i, q.p (a i)) * (q.p v * P (prepend a v))
  rw [Fintype.prod_option]
  simp only [prepend];ring

theorem draw_avg (r : V → ℕ) (hn : 0 < velocity r F) (f : V → ℝ) :
    (drawLaw F r hn).avg f = (∑ v ∈ F, (r v:ℝ)*f v)/velocity r F := by
  simp only [Law.avg,drawLaw,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun v _ => by ring

theorem price_fourth {β : ℝ} (hb : 0 ≤ β) (hv : 0 < velocity r F)
    (ht : Band M b r L) (d g : ℕ) (hd : d ≤ u)
    (a : Fin 3 → V) :
    (drawLaw F r hv).avg (fun v => pr (fun x => Opportunity M F r u g x ≤ β ∧
      Long M F d u g (fun _ => u) (prepend a v) x)) ≤
        (overhead * (β/velocity r F)) * pr (Plain M F d (fun _ => u) a (u+g)) := by
  rw [draw_avg]
  exact (div_le_div_of_nonneg_right
    (fourth_slot M F d u g a hb ht.rule ht.speed hd (by simp)) hv.le).trans_eq (by ring)

end Barrier.Rows
