import Barrier.DeepSum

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

def zeroCost (A : ℝ) (n k U T : ℕ) :=
  (1+3*(2*((U:ℝ)+T)))*bulk A n (trend n k U 0*n)

omit hr in
theorem initial_sum :
    pr (initial S rows c n k U T R t) ≤ zeroCost A n k U T := by
  let M := run n k U R S (rows c) (span k U T) 0
  let f v := (((U+T:ℕ):ℝ)/n)*(speed S.fresh R v:ℝ)
  have hn : (0:ℝ) < n := by exact_mod_cast h.pos
  have ht' : t ≤ 0+(U+T)*(100*k) := by rw [zero_add,Nat.mul_comm];exact ht
  have hp (v) : pr (stripP M v 0 t) ≤ f v := strip_clock S rows c h (Nat.zero_le _) ht' v
  refine le_trans (union_bound (I:=rows c) (Q:=fun i => pen M (S.edge i) 0 t) (fun _ hh => hh)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (upper_sum S q rows c h hA hs hc hg hsmall hf (Nat.zero_le _))
    (by positivity : 0 ≤ 1+3*(2*((U:ℝ)+T))))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hz : velocity (speed S.fresh R) (S.edge i) ≤ 2*n := by
    linarith only [(abs_le.mp (hf c i hi)).2,mul_le_mul_of_nonneg_right hg' hn.le]
  have hb : ∑ v ∈ S.edge i, f v ≤ 2*((U:ℝ)+T) := by
    unfold f
    rw [← mul_sum,Nat.cast_add]
    refine (mul_le_mul_of_nonneg_left hz
      (by positivity : 0 ≤ ((U:ℝ)+T)/n)).trans_eq ?_
    field_simp
  exact (pen_price M (S.edge i) (window S (rows c) _ _ h) (Nat.zero_le _) (fun v _ => hp v)).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb
      (by norm_num))) (pr_nn _))

def jamCost (A : ℝ) (n k U T m : ℕ) :=
  zeroCost A n k U T + ∑ u ∈ Icc m (U+T), depthCost A u * 161

omit ht in
theorem jam_bound (hi : Bool → ℕ) (hsum : hi true + hi false = 2*cut k U)
    (m J : ℕ) (hm : m*(100*k) ≤ hi c) (hu : hi c ≤ span k U T) :
    pr (fun x => (game S rows h hi hsum J x).Jam c (hi c-m*(100*k))) ≤ jamCost A n k U T m := by
  let P := initial S rows c n k U T R (hi c)
  let Q := cell S rows c n k U T R (hi c)
  let B := Icc m (hi c/(100*k))
  refine (Arena.union_two (fun x => P (reflect c x)) (fun x => ∃ u ∈ B, Q u (reflect c x))
    (capture S rows c h hi hsum m J hm)).trans (add_le_add ?_ ?_)
  · exact (invariant c P).le.trans (initial_sum S q rows c h hA hs hc hg hsmall hf hu hg')
  refine (union_bound (I:=B) (Q:=fun u x => Q u (reflect c x)) (fun _ hx => hx)).trans ?_
  have hh : hi c/(100*k) ≤ U+T := by
    have hk := h.fine
    have he : hi c < (U+T+1)*(100*k) := by
      rw [Nat.add_mul,one_mul,Nat.mul_comm (U+T)]
      unfold span at hu;omega
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr he)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show B ⊆ Icc m (U+T) from Icc_subset_Icc le_rfl hh)
    (fun u _ _ => mul_nonneg (coeff_nn A u) (by norm_num : (0:ℝ) ≤ 161)))
  exact sum_le_sum fun u hμ => (invariant c (Q u)).le.trans
    (cell_sum S q rows c h hA hs hc hg hsmall hf hu hr hg' (mem_Icc.mp hμ).2)

end Barrier.Deep
