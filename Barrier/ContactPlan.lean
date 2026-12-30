import Barrier.TripleIntegral
import Barrier.LinkClock
noncomputable section
namespace Barrier.Rows
open Finset ErdosAsymptotic.Grid
open scoped Classical
variable {V R ι : Type} [Fintype V] [DecidableEq V] {D : ℕ} [NeZero D]
    (M : System V (Fin D) R) (F : Finset V)

open Triples Plant
def pairs := (F ×ˢ M.rows).filter fun z => contact M F z.1 z.2
def resid (i : V × R) := M.edge i.2 \ F
def velocity (r : V → ℕ) (F : Finset V) := ∑ v ∈ F, (r v:ℝ)

variable (r : V → ℕ) (hn : 0 < velocity r F)
def drawLaw (h : 0 < velocity r F) : Law V where
  p v := if v ∈ F then (r v:ℝ) / velocity r F else 0
  nn v := by split <;> [exact div_nonneg (by positivity) h.le;exact le_rfl]
  unit := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    simp only [div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ h.ne'

def contactPlan (h : 0 < velocity r F) (n Q H b : ℝ) : Plan V (V × R) (Fin D) :=
  ⟨drawLaw F r h,M.time,resid M F,Prod.fst,fun i => r i.1,fun v => r v,n,Q,H,b⟩

variable {n Q H b : ℝ}
theorem valid_plan (hp : 0 < n) (hw : n ≤ velocity r F)
    (hq : 0 < Q) (hh : 0 ≤ H) (hb : 1 ≤ b) (he : n ≤ Q*H) :
    (contactPlan M F r (hp.trans_le hw) n Q H b).Valid := by
  refine ⟨fun _ => Nat.cast_nonneg _,fun _ => Nat.cast_nonneg _,hp,hq,hb,hh,he,?_⟩
  intro i
  change (if i.1 ∈ F then (r i.1:ℝ)/velocity r F else 0) ≤ (r i.1:ℝ)/n
  split
  · exact div_le_div_of_nonneg_left (by positivity) hp hw
  positivity

theorem play_plain (n Q H b : ℝ) {d w c : ℕ} {a : Fin 3 → V} {l : Fin 3 → ℕ}
    (hc : l 0 ≤ c) (x : V → Fin D) (hx : Plain M F d l a w x) :
    (contactPlan M F r hn n Q H b).plays d c w (pairs M F) x a := by
  let p := contactPlan M F r hn n Q H b
  let S := mask M.time w x
  let t := p.trial d c w S
  obtain ⟨v,hv,ht⟩ := hx
  have hh (k) : ∃ i ∈ M.rows, contact M F (a k) i ∧ v k ∈ M.edge i ∧
      ∀ z ∈ M.edge i, z ∉ F → z ≠ v k → stamp M x z < stamp M x (v k) ∧ stamp M x z ≤ l k :=
    (ht k).1.2.2
  choose i hi ho hm hs using hh
  let j (k) := (a k,i k)
  have hm' (k) : v k ∈ p.A (j k) := mem_sdiff.mpr ⟨hm k,(ht k).1.2.1⟩
  have hsub (k) : p.A (j k) ⊆ S := by
    intro z hz
    obtain ⟨he,ha⟩ := mem_sdiff.mp (show z ∈ M.edge (i k) \ F from hz)
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_cases heq : z = v k
    · subst z;exact (ht k).2
    exact (hs k _ he ha heq).1.le.trans (ht k).2
  have seen (k) (z) (hz : z ∈ p.A (j k)) : t.time (x,a) z = stamp M x z :=
    if_pos (hsub k hz)
  change t.win (ready (pairs M F) p.A S) (x,a)
  refine ⟨j,v,hv,?_,fun k => ⟨?_,rfl,hm' k,?_,?_⟩⟩
  · refine card_le_one.mpr fun z hz y hy => ?_
    have he (z) (hz : z ∈ (t.A (j 0)).filter fun w => t.c < t.time (x,a) w) : z = v 0 := by
      obtain ⟨hz',hh'⟩ := mem_filter.mp hz
      rw [seen _ _ hz'] at hh'
      obtain ⟨hm₀,ho₀⟩ := mem_sdiff.mp (show z ∈ M.edge (i 0) \ F from hz')
      exact Classical.byContradiction fun hne => hh'.not_ge ((hs _ _ hm₀ ho₀ hne).2.trans hc)
    exact (he _ hz).trans (he _ hy).symm
  · have hx' : a k ∈ M.edge (i k) ∩ F := by rw [show _ = _ from ho k];simp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp hx').2,hi k⟩,ho k⟩,hsub k⟩
  · unfold Trial.high;rw [seen _ _ (hm' k)];exact (ht k).1.1
  intro z hz hne
  rw [seen _ _ hz,seen _ _ (hm' k)]
  obtain ⟨hm₀,ho₀⟩ := mem_sdiff.mp (show z ∈ M.edge (i k) \ F from hz)
  exact (hs k z hm₀ ho₀ hne).1

end Barrier.Rows
