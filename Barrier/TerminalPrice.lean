import Barrier.TerminalClock
import Barrier.SingleLabel

noncomputable section
namespace Barrier.Close
open Rows Factory Finset ErdosAsymptotic.Grid Real Restrict ShortCut Arena
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
    {S : Board V I} {q : Rates} {rows : Bool → Finset I} {c : Bool}
    {n k U T R t u w j s J l : ℕ} [NeZero (size n k)] {A η X B g : ℝ}

open Deep

def endFee (A : ℝ) (j : ℕ) :=
  2*A^2*savingEnd j * (80200*((j:ℝ)+1)) * (145*((j:ℝ)+1))

theorem end_nn (A : ℝ) (j : ℕ) : 0 ≤ endFee A j := by
  unfold endFee savingEnd;positivity

theorem arrange_end {x y p r z d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hr : 0 ≤ r) (hd : 0 < d)
    (hp : p ≤ x*(80200*((j:ℝ)+1)*r/d)*(145*((j:ℝ)+1)*y))
    (hu : x*y ≤ 2*A^2*n*z*savingEnd j) :
    p ≤ endFee A j*n/d*(z*r) := by
  let a := 80200*((j:ℝ)+1)*r/d*(145*((j:ℝ)+1))
  calc
    _ ≤ x*y*a := hp.trans_eq (by unfold a;ring)
    _ ≤ (2*A^2*n*z*savingEnd j)*a := mul_le_mul_of_nonneg_right hu (by unfold a;positivity)
    _ = _ := by unfold a endFee;ring

def witness (M : System V (Fin (size n k)) I) (F E : Finset V) (v : V)
    (s j l w : ℕ) (x : V → Fin (size n k)) :=
  Caught M F s (s+l*(100*k)) (s+1+j*(100*k)) l {v} x ∧
    pen M (E \ F) w (w+reach j*(100*k)) x

variable (h : Control S q rows n k U T R A η X B g)
    {i e : I} {v : V} 
include h

theorem Control.end_pen (he : e ∈ rows c) (hw : w ≤ span k U T) :
    let M := sys S rows c n k U T R
    pr (pen M (S.edge e \ S.edge i) w (w+reach j*(100*k))) ≤
      145*((j:ℝ)+1)*pr (filled M (S.edge e \ S.edge i) w) := by
  intro M
  let r := speed S.fresh R
  let f v := (reach j:ℝ)/n * r v
  have h₁ := pen_price M (S.edge e \ S.edge i) (window S _ _ _ h.fit)
    hw (t:=w+reach j*(100*k)) (f:=f)
    (fun v _ => strip_clock S rows c h.fit hw le_rfl v)
  refine h₁.trans (mul_le_mul_of_nonneg_right ?_ (pr_nn _))
  have hv : ∑ v ∈ S.edge e \ S.edge i, f v ≤ ∑ v ∈ S.edge e, f v :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by unfold f;positivity)
  have hm : ∑ v ∈ S.edge e, f v ≤ 2*(reach j:ℝ) := by
    unfold f;rw [← mul_sum]
    have := h.np
    refine (mul_le_mul_of_nonneg_left (h.usual_size he).2
      (by positivity : 0 ≤ (reach j:ℝ)/n)).trans_eq ?_
    field_simp
  have hu := hv.trans hm
  unfold reach at hu
  push_cast at hu
  linarith only [hu,Nat.cast_nonneg (α:=ℝ) j]

theorem Control.end_price (hi : i ∈ rows (!c)) (he : e ∈ rows c)
    (hc : S.edge e ∩ S.edge i = {v}) (hu : s+1+j*(100*k) ≤ span k U T)
    (hj : 1 ≤ j) (hl : l ≤ j) (hw : s+1 = w+(j-l)*(100*k)) :
    let M := sys S rows c n k U T R
    pr (witness M (S.edge i) (S.edge e) v s j l w) ≤
      endFee A j*n/size n k * (weights S q c i e * (speed S.fresh R v:ℝ)) := by
  intro M
  have hv := (mem_inter.mp (show v ∈ S.edge e ∩ S.edge i by rw [hc];simp)).2
  have hz := singleton_inside (M:=M) (t:=s+l*(100*k)) (l:=l)
    h.fit (window S _ _ _ h.fit).band hv (h.usual_size hi).2 hj hu
  have hd : (0:ℝ) < size n k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hf := prod_nonneg (s:=S.edge i) (fun v _ => density_nn M s (s+l*(100*k)) v)
  refine arrange_end (mul_nonneg (by positivity) hf) (pr_nn _) (wnn S q _ _ _)
    (Nat.cast_nonneg _) hd ?_ (h.end_product hi he hc hu hl hw)
  unfold witness
  have hr := caught_reads M (S.edge i) (s:=s) (t:=s+l*(100*k)) (u:=s+1+j*(100*k)) (j:=l)
    (singleton_subset_iff.mpr hv)
  rw [separate hr (pen_reads M _ _ (fun _ ha => not_not.mpr (mem_sdiff.mp ha).2))]
  exact mul_le_mul hz (h.end_pen (i:=i) he (by omega)) (pr_nn _) ((pr_nn _).trans hz)

end Barrier.Close
