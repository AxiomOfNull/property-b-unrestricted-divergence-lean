import Barrier.ShortFee

noncomputable section
namespace Barrier.ShortCut
open Finset ErdosAsymptotic.Grid Real Plant
open scoped Classical
variable {V I C : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Rows Factory Restrict
variable (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R l : ℕ} [NeZero (size n k)] {a A η X B g : ℝ}



variable {s t : ℕ} {F : Finset V} {d : ℝ}


theorem multiply_fee {u x y r B z w n : ℝ}
    (hn : 0 < n) (hu : 0 ≤ u) (hr : 0 ≤ r) (hb : 0 ≤ B) (hw : 0 ≤ w)
    (ht : u*r ≤ z) (hp : x*y ≤ B*n*w) : u/n*x*(r*y) ≤ B*(w*z) := by
  calc
    _ = (x*y)*(u*r/n) := by ring
    _ ≤ (B*n*w)*(u*r/n) := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = B*(w*(u*r)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hw) hb

def alert (n k U T R s t : ℕ) (a d : ℝ) (i : I) (x : V → Fin (size n k)) :=
  let M := run n k U R S (rows c) (span k U T) 0
  warning M (speed S.fresh R) (S.edge i) s t d n x ∧ ¬ crowd M (S.edge i) t a n x

variable (h : Fits n k U T R) (hA : 0 < A) (hs : Pruned q S A n η X B g)
    (hc : ∀ b, ∀ i ∈ rows b, S.live b i) (hg : 0 ≤ g) (hg' : g ≤ 1)
    (hsmall : 2*((U:ℝ)+T)*g ≤ 1)
    (hf : ∀ b, ∀ i ∈ rows b, |velocity (speed S.fresh R) (S.edge i)-n| ≤ g*n)
include h hA hs hc hg hg' hsmall hf

variable (hr : q.R = (R:ℝ)) (ha : 0 < a) (hd : 20*a < d)
    (hst : s ≤ t) (ht : t ≤ span k U T) (hw : t ≤ s+(l+1)*(100*k))
include hr ha hd hst ht hw

theorem alert_cost {i : I} (hi : i ∈ rows (!c)) :
    pr (alert S rows c n k U T R s t a d i) ≤
      ∑ j, pairCost A l * ((S.side q.z (!c)).w i * (S.side q.z c).w j * fee S q n a d l i j) := by
  let M := run n k U R S (rows c) (span k U T) 0
  let r := speed S.fresh R
  let F := S.edge i
  have hn : (0:ℝ) < n := by exact_mod_cast h.pos
  have h₀ : 0 < d := by linarith
  have hu : velocity r F ≤ 2*n := by
    linarith only [(abs_le.mp (hf _ _ hi)).2,
      mul_le_mul_of_nonneg_right hg' (Nat.cast_nonneg (α:=ℝ) n)]
  have h₁ := warning_bound M r F hn ha hd (by unfold lengthCost;positivity : 0 ≤ lengthCost l)
    (fun v hv => if_pos hv) hu (strip_gate S rows c h (hst.trans ht) hw (F:=F))
  have h₂ := toll_nn (L₀:=lengthCost l) ha h₀ (excess M r F n a)
  have hp : 0 ≤ pairCost A l := by unfold pairCost;positivity
  refine h₁.trans (le_trans (mul_le_mul_of_nonneg_left (speed_sum M r F t)
    (mul_nonneg (div_nonneg h₂ hn.le) (pr_nn _))) ?_)
  rw [mul_sum]
  refine unique_sum S F _ _ (fun j => mul_nonneg hp (mul_nonneg
    (mul_nonneg ((S.side q.z (!c)).nn i) ((S.side q.z c).nn j)) (fee_nn S q ha h₀ i j))) ?_
  intro y hy
  obtain ⟨hm,hcon⟩ := mem_filter.mp hy
  have he : S.edge y.2 ∩ S.edge i = {y.1} := hcon
  have hj : y.2 ∈ rows c := (mem_product.mp hm).2
  refine ⟨he,?_⟩
  exact multiply_fee hn h₂ (Nat.cast_nonneg (r y.1)) hp
    (mul_nonneg ((S.side q.z (!c)).nn i) ((S.side q.z c).nn y.2))
    (fee_contact S q rows c (k:=k) (U:=U) (T:=T) (l:=l) hs hr ha h₀ he)
    (pair_cost S q rows c h hA hs hc hg hg' hsmall hf hst ht hw hi hj he)

end Barrier.ShortCut
