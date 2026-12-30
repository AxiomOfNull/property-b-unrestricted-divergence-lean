import Barrier.StripGate

noncomputable section
namespace Barrier.ShortCut
open Finset ErdosAsymptotic.Grid Real Plant
open scoped Classical
variable {V I C : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Rows Factory Restrict
variable (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R l : ℕ} [NeZero (size n k)] {a A η X B g : ℝ}



variable {s t : ℕ} {F : Finset V} {d : ℝ}


variable (h : Fits n k U T R) (hA : 0 < A) (hs : Pruned q S A n η X B g)
    (hc : ∀ b, ∀ i ∈ rows b, S.live b i) (hg : 0 ≤ g) (hg' : g ≤ 1)
    (hsmall : 2*((U:ℝ)+T)*g ≤ 1)
    (hf : ∀ b, ∀ i ∈ rows b, |velocity (speed S.fresh R) (S.edge i)-n| ≤ g*n)
include h hA hs hc hg hg' hsmall hf

theorem pair_cost (hst : s ≤ t) (ht : t ≤ span k U T) (hw : t ≤ s+(l+1)*(100*k))
    {i j : I} (hi : i ∈ rows (!c)) (hj : j ∈ rows c)
    {v : V} (hv : S.edge j ∩ S.edge i = {v}) :
    let M := run n k U R S (rows c) (span k U T) 0
    pr (above M (S.edge i) s) * pr (filled M (S.edge j \ S.edge i) t) ≤
      pairCost A l * n * ((S.side q.z (!c)).w i * (S.side q.z c).w j) := by
  intro M
  have hu := tilt_window h (hst.trans ht) hg hsmall (hf _ _ hi) (hf _ _ hj)
    (speed_le _ h.nonzero v) hv
  have h₁ : velocity (speed S.fresh R) (S.edge j) ≤ 2*n := by
    linarith only [(abs_le.mp (hf _ _ hj)).2,
      mul_le_mul_of_nonneg_right hg' (Nat.cast_nonneg (α:=ℝ) n)]
  have h₂ := gap (F:=S.edge i) (j₀:=l) h hst (by
    exact hw.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)) h₁
  have h₃ : -(∑ v ∈ S.edge i,Rows.delta M s v) +
      (∑ v ∈ S.edge j \ S.edge i,Rows.delta M t v) ≤ 3+4*((l:ℝ)+2) := by
    rw [drift S (rows c) 0 h (hst.trans ht),drift S (rows c) 0 h ht]
    unfold trend at hu ⊢
    linarith only [hu,h₂]
  refine le_trans (mul_le_mul (above_cost M (S.edge i) s) (filled_cost M _ t)
    (pr_nn _) (by positivity)) ?_
  rw [mul_mul_mul_comm,← Real.exp_add,← pow_add,← card_union_of_disjoint (disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx),
    mass_pair hv]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₃) (by positivity)).trans_eq ?_
  rw [unscale S hA h.pos hs (hc _ _ hi),unscale S hA h.pos hs (hc _ _ hj)]
  unfold pairCost
  generalize (S.side q.z (!c)).w i = x
  generalize (S.side q.z c).w j = y
  generalize exp _ = z
  linear_combination 2*A^2*x*y*z*(sq_sqrt (Nat.cast_nonneg (α:=ℝ) n))

end Barrier.ShortCut
