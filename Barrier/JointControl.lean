import Barrier.TwoTests
import Barrier.TailPrice

noncomputable section
namespace Barrier.Close
open Rows Factory Finset ErdosAsymptotic.Grid Real Restrict ShortCut Arena
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
    {S : Board V I} {q : Rates} {rows : Bool → Finset I} {c : Bool}
    {n k U T R t u w j s J l : ℕ} [NeZero (size n k)] {A η X B g : ℝ}

structure Control (S : Board V I) (q : Rates) (rows : Bool → Finset I)
    (n k U T R : ℕ) (A η X B g : ℝ) : Prop where
  fit : Fits n k U T R
  pos : 0 < A
  pruned : Pruned q S A n η X B g
  live : ∀ b, ∀ i ∈ rows b, S.live b i
  speedEq : q.R = (R:ℝ)
  fine : 2*(∑ v, speed S.fresh R v) ≤ k
  narrow : 1000*(U+T+1)*R ≤ n
  nn : 0 ≤ g
  tiny : g ≤ 1/1000
  small : 2*((U:ℝ)+T)*g ≤ 1
  width : ∀ b, ∀ i ∈ rows b, |velocity (speed S.fresh R) (S.edge i)-n| ≤ g*n

def weights (S : Board V I) (q : Rates) (c : Bool) (i e : I) :=
  (S.side q.z (!c)).w i * (S.side q.z c).w e

theorem wnn (S : Board V I) (q : Rates) (c : Bool) (i e : I) :
    0 ≤ weights S q c i e :=
  mul_nonneg ((S.side q.z (!c)).nn i) ((S.side q.z c).nn e)

namespace Control
variable (h : Control S q rows n k U T R A η X B g)
    {i e : I} {v : V} 
include h

theorem np : (0:ℝ) < n := by exact_mod_cast h.fit.pos

theorem slow : 1000*(R:ℝ) ≤ n := by
  exact_mod_cast (show 1000*R ≤ n from le_trans (Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_right _ (by omega : 0 < U+T+1))) h.narrow)

theorem usual_size (hi : i ∈ rows c) :
    999/1000*(n:ℝ) ≤ velocity (speed S.fresh R) (S.edge i) ∧
    velocity (speed S.fresh R) (S.edge i) ≤ 2*n := by
  have := mul_le_mul_of_nonneg_right h.tiny h.np.le
  constructor <;> linarith [abs_le.mp (h.width _ _ hi),h.np]

theorem tail_size (he : e ∈ rows c) (hc : S.edge e ∩ S.edge i = {v}) :
    99/100*(n:ℝ)+(n/2:ℝ)/wide j ≤ velocity (speed S.fresh R) (S.edge e \ S.edge i) := by
  have h₁ := sum_sdiff (f:=fun x => (speed S.fresh R x:ℝ))
    (show S.edge e ∩ S.edge i ⊆ S.edge e from inter_subset_left)
  rw [sdiff_inter_self_left,hc,sum_singleton] at h₁
  have h₂ : (n/2:ℝ)/wide j ≤ (n:ℝ)/800 := by
    unfold wide
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) j]
  have hr : (speed S.fresh R v:ℝ) ≤ R := by exact_mod_cast speed_le S.fresh h.fit.nonzero v
  have ha := (h.usual_size he).1
  unfold velocity at ha ⊢
  linarith only [ha,h₁,h₂,hr,h.slow,h.np]

theorem pair (hi : i ∈ rows (!c)) (he : e ∈ rows c) (hc : S.edge e ∩ S.edge i = {v}) :
    (1/2:ℝ)^(S.edge i).card * (1/2:ℝ)^(S.edge e \ S.edge i).card =
      2*A^2*n*weights S q c i e := by
  rw [← pow_add,← card_union_of_disjoint (disjoint_left.mpr fun _ hx hy =>
    (mem_sdiff.mp hy).2 hx),mass_pair hc,unscale S h.pos h.fit.pos h.pruned (h.live _ _ hi),
    unscale S h.pos h.fit.pos h.pruned (h.live _ _ he)]
  unfold weights
  generalize (S.side q.z (!c)).w i = x
  generalize (S.side q.z c).w e = y
  linear_combination 2*A^2*x*y*(sq_sqrt (Nat.cast_nonneg (α:=ℝ) n))

theorem prefix_upper {c : Bool} (hw : w ≤ span k U T) (v : V) :
    prefixProb (run n k U R S (rows c) (span k U T) 0) w v ≤ 51/100 := by
  have hx := Profile.through _ (profile S (rows c) (span k U T) 0 h.fit)
    (window S (rows c) _ _ h.fit).band hw v
  simp only [ite_self,zero_mul,add_zero] at hx
  have hb : |trend n k U w| * speed S.fresh R v ≤ 1/50 := by
    refine le_trans (mul_le_mul (radial h.fit hw) (Nat.cast_le.mpr (speed_le _ h.fit.nonzero v))
      (by positivity) (by unfold radius;positivity)) ?_
    unfold radius
    rw [div_mul_eq_mul_div,div_le_iff₀ h.np]
    have ht : 1000*((U:ℝ)+T+1)*R ≤ n := by exact_mod_cast h.narrow
    linarith [Nat.cast_nonneg (α:=ℝ) R,h.np]
  have hu := (mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)).trans hb
  unfold trend at hu
  linarith
end Control

end Barrier.Close
