import Barrier.TerminalPrice

noncomputable section
namespace Barrier.Close
open Rows Factory Finset ErdosAsymptotic.Grid Real Restrict ShortCut Arena
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
    {S : Board V I} {q : Rates} {rows : Bool → Finset I} {c : Bool}
    {n k U T R t u w j s J l : ℕ} [NeZero (size n k)] {A η X B g : ℝ}

def endAt (S : Board V I) (rows : Bool → Finset I) (c : Bool)
    (n k U T R s j : ℕ) (f : Bool) (i : I) (x : V → Fin (size n k)) :=
  let M := sys S rows c n k U T R
  ∃ y ∈ pairs M (S.edge i), witness M (S.edge i) (S.edge y.2) y.1 s j
    (quota j f) (before s j (100*k) f) x

def endCost (A : ℝ) (j : ℕ) := 2*(2*((reach j:ℝ)*endFee A j*161))

theorem endCost_nn (A : ℝ) (j : ℕ) : 0 ≤ endCost A j := by
  have := end_nn A j
  unfold endCost;positivity

theorem count_last (f : Bool) (hn : 0 < n) (hk : 0 < k) :
    ((lastSet t j (100*k) f).card:ℝ) * (endFee A j*n/size n k*161) ≤
      (reach j:ℝ)*endFee A j*161 := by
  have ht : (lastSet t j (100*k) f).card ≤ reach j*(100*k) := by
    refine le_trans (card_filter_le _ _) ?_
    rw [Nat.card_Ico];omega
  have h₁ := end_nn A j
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (by positivity)).trans_eq ?_
  unfold size
  push_cast;field_simp

variable (h : Control S q rows n k U T R A η X B g)
    {i e : I} {v : V} 
include h

theorem Control.end_one (f : Bool) (c : Bool)
    (hj : 1 ≤ j) (ht : t ≤ span k U T) :
    pr (fun x => ∃ s ∈ lastSet t j (100*k) f, ∃ i ∈ rows (!c),
      endAt S rows c n k U T R s j f i (reflect c x)) ≤
      (reach j:ℝ)*endFee A j*161 := by
  let P s x := ∃ i ∈ rows (!c), endAt S rows c n k U T R s j f i x
  refine (union_bound (I:=lastSet t j (100*k) f) (Q:=fun s x => P s (reflect c x))
    (fun _ hx => hx)).trans ?_
  refine le_trans ?_ (count_last (t:=t) f h.fit.pos h.fit.fine)
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun s hs => ?_
  change pr (fun x => P s (reflect c x)) ≤ _
  rw [invariant c (P s)]
  have := end_nn A j
  refine h.collect c (by positivity) ?_
  intro i hi
  let M := sys S rows c n k U T R
  refine (union_bound (I:=pairs M (S.edge i)) (Q:=fun y =>
    witness M (S.edge i) (S.edge y.2) y.1 s j (quota j f) (before s j (100*k) f))
    (fun _ hx => hx)).trans ?_
  refine sum_le_sum fun y hy => ?_
  obtain ⟨hm,hv⟩ := mem_filter.mp hy
  obtain ⟨hu,hb⟩ := (mem_filter.mp hs).2
  exact h.end_price (e:=y.2) (v:=y.1) hi (mem_product.mp hm).2 hv (hu.trans ht)
    hj (by cases f <;> simp [quota]) (Nat.sub_add_cancel hb).symm

end Barrier.Close
