import Barrier.GrowingScale
import Barrier.GrowingPrice

noncomputable section
namespace Barrier.Close
open Rows Factory Finset ErdosAsymptotic.Grid Real Restrict ShortCut Arena
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
    {S : Board V I} {q : Rates} {rows : Bool → Finset I} {c : Bool}
    {n k U T R t u w j s J l : ℕ} [NeZero (size n k)] {A η X B g : ℝ}

def tripleFee (A : ℝ) (j : ℕ) := 288*(wide j)^2*(4*((j:ℝ)+1))*price A j

theorem triple_nn (A : ℝ) (j : ℕ) : 0 ≤ tripleFee A j := by
  have := price_nonneg A j
  unfold tripleFee;positivity

def occurs (S : Board V I) (rows : Bool → Finset I) (c : Bool) (n k U T R l j : ℕ)
    (f : Bool) (i : I) (x : V → Fin (size n k)) :=
  ∃ a ∈ windows l j (100*k) f, (slot j (100*k) f a).event
    (sys S rows c n k U T R) (S.edge i) (speed S.fresh R) x

variable (h : Control S q rows n k U T R A η X B g)
    {i e : I} {v : V} 
include h

theorem Control.growing_integral (c f : Bool) (hj : 100 < j)
    (hl : l+(j+1)*(100*k) ≤ span k U T) :
    pr (fun x => ∃ i ∈ rows (!c), occurs S rows c n k U T R l j f i x) ≤ tripleFee A j * 161 := by
  refine h.collect c (triple_nn A j) ?_
  intro i hi
  let M := sys S rows c n k U T R
  let r := speed S.fresh R
  let F := S.edge i
  let W (y : V × I) := price A j * (n/2:ℝ)^2 * weights S q c i y.2 / charge j f
  have hn : 0 < (n:ℝ)/2 := half_pos h.np
  have hb : (n:ℝ)/2 ≤ velocity r F := by
    have := (h.usual_size hi).1
    unfold r F;linarith only [this,h.np]
  obtain ⟨hq,hq',hq''⟩ := qfacts h.np j f
  have ht := (window S (rows c) (span k U T) 0 h.fit).band
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hn)
  refine le_trans (mul_le_mul_of_nonneg_right (union_bound (I:=windows l j (100*k) f)
    (Q:=fun a => (slot j (100*k) f a).event M F r) (fun _ hx => hx)) (sq_nonneg _)) ?_
  refine le_trans (contact_integral M F ht (mesh_fine S h.fit h.fine) hn hb hq
    (charge_pos _ _).le (wide_one j) hq' _ (slot j (100*k) f) (99/100*n) ?_ W ?_ ?_) ?_
  · intro a ha
    obtain ⟨hz,he,hz',hc⟩ := setup h.fit hl ha hj
    refine ⟨hz,he,hz',low_rate M h.fit ?_ (h.prefix_upper hz.2.1) hc⟩
    intro y hy
    obtain ⟨hm,hv⟩ := mem_filter.mp hy
    exact h.tail_size (c:=c) (e:=y.2) (i:=i) (v:=y.1) (mem_product.mp hm).2 hv
  · intro y _
    exact div_nonneg (mul_nonneg (mul_nonneg (price_nonneg _ _) (sq_nonneg _))
      (wnn S q _ _ _)) (charge_pos _ _).le
  · intro y hy a ha
    obtain ⟨hm,hv⟩ := mem_filter.mp hy
    obtain ⟨hz,he,_⟩ := setup h.fit hl ha hj
    rw [← he]
    exact h.growing_price (s:=a-(j+1)*(100*k)) (v:=y.1) (e:=y.2)
      hj hi (mem_product.mp hm).2 hv hz.2.1
  rw [mul_sum,sum_mul]
  exact sum_le_sum fun y _ => scale_cost hn (charge_pos _ _) (price_nonneg _ _)
    (Nat.cast_nonneg _) (wnn S q c i y.2) hq''

end Barrier.Close
