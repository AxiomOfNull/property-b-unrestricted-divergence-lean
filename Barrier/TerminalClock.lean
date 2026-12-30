import Barrier.GatherCosts

noncomputable section
namespace Barrier.Close
open Rows Factory Finset ErdosAsymptotic.Grid Real Restrict ShortCut Arena
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
    {S : Board V I} {q : Rates} {rows : Bool → Finset I} {c : Bool}
    {n k U T R t u w j s J l : ℕ} [NeZero (size n k)] {A η X B g : ℝ}

def savingEnd (j : ℕ) := exp (7-(j:ℝ)/20)
def reach (j : ℕ) := 24*(j+1)
def quota (j : ℕ) (f : Bool) := if f then j else 0
def before (s j d : ℕ) (f : Bool) := s+1-(j-quota j f)*d
def lastSet (t j d : ℕ) (f : Bool) :=
  (Ico (t-reach j*d) t).filter (fun s => s+1+j*d ≤ t ∧ (j-quota j f)*d ≤ s+1)

theorem tiltEnd (j l : ℕ) (hl : l ≤ j) :
    (4/3:ℝ)^l * exp (7-2*((j-l:ℕ):ℝ)-49/100*l) ≤ savingEnd j := by
  have hh : (4/3:ℝ)^l ≤ exp ((l:ℝ)*(1/3)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp (1/3)]) _
  refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans ?_
  rw [← Real.exp_add,savingEnd,exp_le_exp,Nat.cast_sub hl]
  linarith [show (l:ℝ) ≤ j by exact_mod_cast hl,Nat.cast_nonneg (α:=ℝ) l]

variable (h : Control S q rows n k U T R A η X B g)
    {i e : I} {v : V} 
include h

theorem Control.shifted (hi : i ∈ rows (!c))
    (he : e ∈ rows c) (hc : S.edge e ∩ S.edge i = {v})
    (hu : s+1+j*(100*k) ≤ span k U T) (hl : l ≤ j)
    (hw : s+1 = w+(j-l)*(100*k)) :
    let r := speed S.fresh R
    (-(trend n k U s)-(((s+l*(100*k)-s:ℕ):ℝ)/(2*size n k)))*velocity r (S.edge i) +
      trend n k U w*velocity r (S.edge e \ S.edge i) ≤
      7-2*((j-l:ℕ):ℝ)-49/100*l := by
  intro r
  have hs : s ≤ span k U T := by omega
  have hw' : w ≤ span k U T := by omega
  have hh := delta_one (r:=r) h.fit hw' (speed_le S.fresh h.fit.nonzero v)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (r v)),← abs_mul] at hh
  have hx : velocity r (S.edge e \ S.edge i) + r v = velocity r (S.edge e) := by
    have h₁ := sum_sdiff (f:=fun x => (r x:ℝ))
      (show S.edge e ∩ S.edge i ⊆ S.edge e from inter_subset_left)
    rw [sdiff_inter_self_left,hc,sum_singleton] at h₁
    exact h₁
  have hp := h.fit.fine
  have hd := displacement h.fit (s:=s) (t:=s+1) (l:=1) (by omega)
  rw [Nat.cast_one,Deep.shift_eq h.fit hw] at hd
  have h₁ : 49/100*(l:ℝ) ≤ ((s+l*(100*k)-s:ℕ):ℝ)/(2*size n k)*velocity r (S.edge i) := by
    have hD : (0:ℝ) < size n k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    rw [div_mul_eq_mul_div _ _ (velocity _ _),le_div_iff₀ (by positivity),Nat.add_sub_cancel_left]
    have hf : 98/100*(n:ℝ) ≤ velocity r (S.edge i) := by
      unfold r;linarith only [(h.usual_size hi).1,h.np]
    have hprod := mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (l:ℝ)*(100*k))
    unfold size;push_cast;linarith only [hprod]
  rw [show velocity r (S.edge e \ S.edge i) = velocity r (S.edge e) - r v by linarith only [hx]]
  have ha := (abs_le.mp (centered h.fit hs h.nn h.small (h.width _ _ hi))).1
  have hb := (abs_le.mp (centered h.fit hw' h.nn h.small (h.width _ _ he))).2
  unfold r at *
  linarith only [hd,h₁,(abs_le.mp hh).1,ha,hb]

theorem Control.end_product (hi : i ∈ rows (!c))
    (he : e ∈ rows c) (hc : S.edge e ∩ S.edge i = {v})
    (hu : s+1+j*(100*k) ≤ span k U T) (hl : l ≤ j)
    (hw : s+1 = w+(j-l)*(100*k)) :
    let M := sys S rows c n k U T R
    (4/3:ℝ)^l * (∏ v ∈ S.edge i, density M s (s+l*(100*k)) v) *
      pr (filled M (S.edge e \ S.edge i) w) ≤ 2*A^2*n*weights S q c i e * savingEnd j := by
  intro M
  let r := speed S.fresh R
  let t := s+l*(100*k)
  have ht := (window S (rows c) (span k U T) 0 h.fit).band
  have hp := profile S (rows c) (span k U T) 0 h.fit
  have hw' : w ≤ span k U T := by omega
  have ht' : t ≤ span k U T := by
    have := Nat.mul_le_mul_right (100*k) hl;unfold t;omega
  have hx (v) : 2*prefixProb M w v = 1+trend n k U w*(r v:ℝ) := by
    rw [Profile.through M hp ht hw'];simp [trend,r]
  have ha := factor_bound (S.edge i) _ _ (density_nn M s t)
    (damped M ht hp (Nat.le_add_right _ _) ht')
  have hb := factor_bound (S.edge e \ S.edge i) (prefixProb M w) _ (fun _ => pr_nn _) hx
  have hh := mul_le_mul ha hb (prod_nonneg fun _ _ => pr_nn _) (by positivity)
  rw [mul_mul_mul_comm,← Real.exp_add,h.pair hi he hc] at hh
  have hn := wnn S q c i e
  have hd := hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (h.shifted hi he hc hu hl hw)) (by positivity))
  unfold filled arrived
  rw [all_pr _ (fun i z => M.time i z ≤ w),mul_assoc]
  refine (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (4/3:ℝ)^l)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (tiltEnd j l hl) (by positivity)

end Barrier.Close
