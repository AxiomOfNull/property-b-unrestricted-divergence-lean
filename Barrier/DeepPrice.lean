import Barrier.DeepProduct

noncomputable section
namespace Barrier.Deep
open Rows Factory Finset ErdosAsymptotic.Grid Real Restrict ShortCut
open scoped Classical

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
    (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R t u w : ℕ} [NeZero (size n k)] {a A η X B g : ℝ}



def depthCost (A : ℝ) (u : ℕ) := 3*((u:ℝ)+1)*(1+6*u)*rate A u

theorem coeff_nn (A : ℝ) (u : ℕ) : 0 ≤ depthCost A u := by
  unfold depthCost rate;positivity

theorem scalar {p z x y b n s : ℝ} (hp : p ≤ ((u:ℝ)+1)/n*s) (h₀ : 0 ≤ p)
    (hn : 0 < n) (hs : s ≤ b) (hz : z ≤ 2*u) (hz' : 0 ≤ z)
    (hx : x ≤ rate A u*n*y) (hx' : 0 ≤ x) (hy : 0 ≤ y) :
    3*p*(1+3*z)*x ≤ depthCost A u*(y*b) := by
  have hh := hp.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  have h₁ : 1+3*z ≤ 1+6*(u:ℝ) := by linarith
  have h₂ := mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 3)
  have h₃ := mul_le_mul h₂ h₁ (by positivity) ((by positivity : 0 ≤ 3*p).trans h₂)
  refine (mul_le_mul h₃ hx hx' ((by positivity : 0 ≤ 3*p*(1+3*z)).trans h₃)).trans_eq ?_
  unfold depthCost
  field_simp


variable (h : Fits n k U T R) (hA : 0 < A) (hs : Pruned q S A n η X B g)
    (hc : ∀ b, ∀ i ∈ rows b, S.live b i) (hg : 0 ≤ g)
    (hsmall : 2*((U:ℝ)+T)*g ≤ 1)
    (hf : ∀ b, ∀ i ∈ rows b, |velocity (speed S.fresh R) (S.edge i)-n| ≤ g*n)
    (ht : t ≤ span k U T) (hw : t = w+u*(100*k))
include h hA hs hc hg hsmall hf ht hw

variable (hr : q.R = (R:ℝ)) (hg' : g ≤ 1)
include hr hg'

theorem link_price {i j : I} (hi : i ∈ rows c) (hj : j ∈ rows (!c))
    {v : V} (hv : S.edge j ∩ S.edge i = {v}) :
    let M := run n k U R S (rows c) (span k U T) 0
    pr (cover M (S.edge i) (S.edge j) v (w-100*k) w t) ≤
      depthCost A u * ((S.side q.z c).w i * (S.side q.z (!c)).w j * speedBill S q i j) := by
  intro M
  let r := speed S.fresh R
  let f v := (u:ℝ)/n * r v
  have hn : (0:ℝ) < n := by exact_mod_cast h.pos
  have hh : w ≤ span k U T := by omega
  have h₁ : v ∈ S.edge i :=
    (mem_inter.mp (hv.symm ▸ mem_singleton_self v : v ∈ S.edge j ∩ S.edge i)).2
  have h₂ : t ≤ w-100*k + (u+1)*(100*k) := by rw [Nat.add_mul];omega
  have hv' : velocity r (S.edge i) ≤ 2*n := by
    linarith only [(abs_le.mp (hf _ _ hi)).2,mul_le_mul_of_nonneg_right hg' hn.le]
  have he : (∑ v ∈ S.edge i, f v) ≤ 2*u := by
    unfold f
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left hv' (by positivity : 0 ≤ (u:ℝ)/n)).trans_eq ?_
    field_simp
  have hp := strip_clock S rows c h ((Nat.sub_le _ _).trans hh) h₂ v
  rw [Nat.cast_add,Nat.cast_one] at hp
  refine (cover_cost M (S.edge i) (window S (rows c) _ _ h) hh (S.edge j) h₁
    (f:=f) (fun v _ => strip_clock S rows c h hh hw.le v) (fun v => by unfold f;positivity)).trans ?_
  exact scalar hp (pr_nn _) hn (speed_contact S q hr hv) he
    (sum_nonneg fun v _ => by unfold f;positivity)
    (product_cost S q rows c h hA hs hc hg hsmall hf ht hw hi hj hv)
    (mul_nonneg (pr_nn _) (pr_nn _)) (mul_nonneg ((S.side q.z c).nn _) ((S.side q.z (!c)).nn _))

end Barrier.Deep
