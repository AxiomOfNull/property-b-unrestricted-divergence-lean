import Barrier.RowPrice

noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Real Restrict
variable (S : Board V I) (q : Rates) (c : Bool) (E F : Finset I)
    {n k U T R : ℕ} [NeZero (size n k)] {A η X B g : ℝ}

def deck : Board V (↥E) :=
  ⟨S.fresh,fun i => S.edge i,fun b i => S.live b i,fun i => S.one i,fun i => S.two i⟩

def part := ∑ i : ↥E, (S.side q.z c).w i

theorem reduce_sum (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i : ↥E, f i ≤ ∑ i, f i := by
  rw [show ∑ i : ↥E, f i = ∑ i ∈ E, f i from sum_attach E f]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ E) (fun i _ _ => hf i)

theorem part_le (hs : Pruned q S A n η X B g) : part S q c E ≤ 1 :=
  (reduce_sum E _ (S.side q.z c).nn).trans (hs.reduced.total_lt c).le

def law (h : 0 < part S q c E) : Law (↥E) where
  p i := (S.side q.z c).w i / part S q c E
  nn i := div_nonneg ((S.side q.z c).nn _) h.le
  unit := by simp only [div_eq_mul_inv,← sum_mul];exact mul_inv_cancel₀ h.ne'

def projected (i : ↥E) := S.edge i ∩ S.fresh

theorem hit_point (hs : Pruned q S A n η X B g) (v : V) :
    ∑ i : ↥E, (S.side q.z c).w i * bit (v ∈ projected S E i) ≤ X/n := by
  rw [← hs.scale.point]
  by_cases hv : v ∈ S.fresh
  · refine le_trans ?_ (hs.reduced.light v hv c)
    simp only [projected,mem_inter,hv,and_true]
    exact reduce_sum E (fun i => (S.side q.z c).w i * bit (v ∈ S.edge i))
      fun i => mul_nonneg ((S.side q.z c).nn _) (bit_nn _)
  simp [projected,hv,bit]
  exact q.point.le

theorem hit_two (hs : Pruned q S A n η X B g) (v w : V) (hvw : v ≠ w) :
    ∑ i : ↥E, (S.side q.z c).w i * bit (v ∈ projected S E i ∧ w ∈ projected S E i)
      ≤ B/(n:ℝ)^2 := by
  rw [← hs.scale.pair]
  have hh (b : Bool) : 0 ≤ S.pairMass q v w b :=
    sum_nonneg fun i _ => mul_nonneg ((S.side q.z b).nn i) (bit_nn _)
  by_cases hv : v ∈ S.fresh ∧ w ∈ S.fresh
  · have hl : S.pairMass q v w c ≤ q.d := by
      have ht := hs.reduced.sparse v hv.1 w hv.2 hvw
      cases c <;> linarith only [ht,hh true,hh false]
    simp only [projected,mem_inter,hv.1,hv.2,and_true]
    exact (reduce_sum E (fun i => (S.side q.z c).w i * bit (v ∈ S.edge i ∧ w ∈ S.edge i))
      fun i => mul_nonneg ((S.side q.z c).nn _) (bit_nn _)).trans hl
  have hz (i : ↥E) : ¬(v ∈ projected S E i ∧ w ∈ projected S E i) :=
    fun hh => hv ⟨(mem_inter.mp hh.1).2,(mem_inter.mp hh.2).2⟩
  simp only [bit_neg (hz _),mul_zero,sum_const_zero]
  exact q.dpos.le


theorem restricted_penalty (hs : Pruned q S A n η X B g) :
    (∑ i : ↥E, ∑ j : ↥F, (S.side q.z c).w i * (S.side q.z (!c)).w j * bit (S.mark i j))
    ≤ 160*η := by
  let f := fun i j : I => (S.side q.z c).w i * (S.side q.z (!c)).w j * bit (S.mark i j)
  have hn (i j) : 0 ≤ f i j :=
    mul_nonneg (mul_nonneg ((S.side q.z c).nn _) ((S.side q.z (!c)).nn _)) (bit_nn _)
  have he : (∑ i, ∑ j, f i j) = S.penalty q := by
    unfold f Board.penalty
    cases c
    · rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      have hmark : S.mark j i = S.mark i j := by
        simp only [Board.mark,and_comm (a:=_ ∈ S.edge j) (b:=_ ∈ S.edge i)]
      rw [hmark,mul_comm ((S.side q.z false).w j)];rfl
    rfl
  refine le_trans ?_ (le_trans hs.reduced.shared (mul_le_mul_of_nonneg_left hs.scale.upper (by norm_num)))
  rw [← he]
  refine le_trans ?_ (reduce_sum E (fun i => ∑ j, f i j) (fun i => sum_nonneg fun j _ => hn i j))
  exact sum_le_sum fun i _ => reduce_sum F (f i) (hn i)

end Barrier.Factory
