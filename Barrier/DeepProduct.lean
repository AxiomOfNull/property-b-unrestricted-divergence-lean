import Barrier.DeepStrip

noncomputable section
namespace Barrier.Deep
open Rows Factory Finset ErdosAsymptotic.Grid Real Restrict ShortCut
open scoped Classical

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
    (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R t u w : ℕ} [NeZero (size n k)] {a A η X B g : ℝ}


def rate (A : ℝ) (u : ℕ) := 2*A^2*exp (3-2*(u:ℝ))

variable (h : Fits n k U T R) (hA : 0 < A) (hs : Pruned q S A n η X B g)
    (hc : ∀ b, ∀ i ∈ rows b, S.live b i) (hg : 0 ≤ g)
    (hsmall : 2*((U:ℝ)+T)*g ≤ 1)
    (hf : ∀ b, ∀ i ∈ rows b, |velocity (speed S.fresh R) (S.edge i)-n| ≤ g*n)
    (ht : t ≤ span k U T) (hw : t = w+u*(100*k))
include h hA hs hc hg hsmall hf ht hw

theorem product_cost {i j : I} (hi : i ∈ rows c) (hj : j ∈ rows (!c))
    {v : V} (hv : S.edge j ∩ S.edge i = {v}) :
    let M := run n k U R S (rows c) (span k U T) 0
    pr (filled M (S.edge i) w) * pr (above M (S.edge j \ S.edge i) t) ≤
      rate A u * n * ((S.side q.z c).w i * (S.side q.z (!c)).w j) := by
  intro M
  have he : (∑ v ∈ S.edge j \ S.edge i, Rows.delta M t v) + Rows.delta M t v =
      ∑ v ∈ S.edge j, Rows.delta M t v := by
    have hh := sum_sdiff (f:=Rows.delta M t) (show S.edge j ∩ S.edge i ⊆ S.edge j from inter_subset_left)
    rw [sdiff_inter_self_left,hv,sum_singleton] at hh
    exact hh
  have hd : Rows.delta M t v ≤ 1 := by
    have hh := ((window S (rows c) (span k U T) 0 h).margin (Nat.zero_le _) ht v).2
    unfold Rows.delta;linarith only [hh]
  have h₁ := close S (rows c) 0 h (by omega : w ≤ span k U T) hg hsmall _ (hf c i hi)
  have h₂ := close S (rows c) 0 h ht hg hsmall _ (hf _ j hj)
  have h₃ : (∑ v ∈ S.edge i,Rows.delta M w v) +
      -(∑ v ∈ S.edge j \ S.edge i,Rows.delta M t v) ≤ 3-2*(u:ℝ) := by
    linarith only [he,hd,shift_eq h hw,(abs_le.mp h₁).2,(abs_le.mp h₂).1]
  refine le_trans (mul_le_mul (filled_cost M _ w) (above_cost M _ t)
    (pr_nn _) (by positivity)) ?_
  rw [mul_mul_mul_comm,← Real.exp_add,← pow_add,← card_union_of_disjoint
    (disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx),mass_pair hv]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₃) (by positivity)).trans_eq ?_
  rw [unscale S hA h.pos hs (hc _ _ hi),unscale S hA h.pos hs (hc _ _ hj)]
  unfold rate
  generalize (S.side q.z c).w i = x
  generalize (S.side q.z (!c)).w j = y
  generalize exp _ = z
  linear_combination 2*A^2*x*y*z*(sq_sqrt (Nat.cast_nonneg (α:=ℝ) n))

end Barrier.Deep
