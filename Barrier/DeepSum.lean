import Barrier.DeepCapture

noncomputable section
namespace Barrier.Deep
open Rows Factory Finset ErdosAsymptotic.Grid Real Restrict ShortCut
open scoped Classical

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
    (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R t u w : ℕ} [NeZero (size n k)] {a A η X B g : ℝ}




variable (h : Fits n k U T R) (hA : 0 < A) (hs : Pruned q S A n η X B g)
    (hc : ∀ b, ∀ i ∈ rows b, S.live b i) (hg : 0 ≤ g)
    (hsmall : 2*((U:ℝ)+T)*g ≤ 1)
    (hf : ∀ b, ∀ i ∈ rows b, |velocity (speed S.fresh R) (S.edge i)-n| ≤ g*n)
    (ht : t ≤ span k U T) (hr : q.R = (R:ℝ)) (hg' : g ≤ 1)
include h hA hs hc hg hsmall hf ht hr hg'

theorem cell_sum (hu : u ≤ t/(100*k)) :
    pr (cell S rows c n k U T R t u) ≤ depthCost A u * 161 := by
  let M := run n k U R S (rows (!c)) (span k U T) 0
  let w := t-u*(100*k)
  let P i (y : V × I) := cover M (S.edge i) (S.edge y.2) y.1 (w-100*k) w t
  have hh : t = w+u*(100*k) := (Nat.sub_add_cancel ((Nat.le_div_iff_mul_le
    (by have := h.fine;positivity : 0 < 100*k)).mp hu)).symm
  have h₁ := pay_speed S q (!c) hs
  unfold duo Sign.bill at h₁
  rw [Bool.not_not] at h₁
  refine (union_bound (I:=rows c) (Q:=fun i x => ∃ y ∈ pairs M (S.edge i), P i y x)
    (fun _ h => h)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (coeff_nn A u))
  simp_rw [mul_sum]
  have nn i j : 0 ≤ depthCost A u *
      ((S.side q.z c).w i * (S.side q.z (!c)).w j * speedBill S q i j) :=
    mul_nonneg (coeff_nn _ _) (mul_nonneg (mul_nonneg ((S.side q.z c).nn i)
      ((S.side q.z (!c)).nn j)) (speed_nn S q i j))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (rows c))
    (fun i _ _ => sum_nonneg fun j _ => nn i j))
  refine sum_le_sum fun i hi => ?_
  refine (union_bound (I:=pairs M (S.edge i)) (Q:=P i) (fun _ h => h)).trans ?_
  refine unique_sum S (S.edge i) _ _ (nn i) ?_
  intro y hy
  obtain ⟨hm,hcon⟩ := mem_filter.mp hy
  exact ⟨hcon,link_price S q rows c h hA hs hc hg hsmall hf ht hh hr hg' hi
    (mem_product.mp hm).2 (v:=y.1) hcon⟩

end Barrier.Deep
