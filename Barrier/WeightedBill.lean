import Barrier.HighDegree

noncomputable section
namespace Barrier.Sign
open Finset ErdosAsymptotic.Grid Real
open scoped Classical
variable {V I X : Type} [Fintype I] [Fintype V] [DecidableEq V] [Fintype X]

variable (w q : I → ℝ)
def bill (f : I → I → ℝ) := ∑ i, ∑ j, w i * q j * f i j

theorem bill_add (f g : I → I → ℝ) :
    bill w q (fun i j => f i j + g i j) = bill w q f + bill w q g := by
  simp only [bill,mul_add,sum_add_distrib]

theorem bill_scale (a : ℝ) (f : I → I → ℝ) :
    bill w q (fun i j => a * f i j) = a * bill w q f := by
  simp only [bill,mul_sum,mul_left_comm a]

theorem bill_first (f : I → ℝ) :
    bill w q (fun i _ => f i) = (∑ i, w i*f i)*(∑ j, q j) := by
  simp only [bill,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem bill_one (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i ≤ 1) (hu : ∑ j, q j ≤ 1) :
    bill w q (fun _ _ => 1) ≤ 1 := by
  rw [bill_first w q (fun _ => 1)]
  simp only [mul_one]
  exact (mul_le_of_le_one_right (sum_nonneg fun i _ => hw i) hu).trans ht

variable (P : I → I → Prop) (d : ℝ)

def missed (i j : I) :=
  bit (i ∉ side q P d) * bit (P i j)

theorem bill_missed (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i ≤ 1) (hd : 0 ≤ d) :
    bill w q (missed q P d) ≤ d := by
  refine le_trans ?_ ((missed_side w q P hw hd).trans (mul_le_of_le_one_right hd ht))
  simp only [bill,missed,degree,mul_sum]
  exact le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)

def leakage (i j : I) :=
  missed q P d i j + missed w (fun a b => P b a) d j i +
  bit (i ∈ side q P d ∧ (∑ a ∈ side q P d, w a) < d)

theorem leakage_nn (i j : I) : 0 ≤ leakage w q P d i j :=
  add_nonneg (add_nonneg (mul_nonneg (bit_nn _) (bit_nn _))
    (mul_nonneg (bit_nn _) (bit_nn _))) (bit_nn _)

theorem bill_leakage (hw : ∀ i, 0 ≤ w i) (hq : ∀ i, 0 ≤ q i)
    (ht : ∑ i, w i ≤ 1) (hu : ∑ j, q j ≤ 1) (hd : 0 ≤ d) :
    bill w q (leakage w q P d) ≤ 3*d := by
  unfold leakage
  rw [bill_add,bill_add,bill_first]
  have hlast : (∑ i, w i * bit (i ∈ side q P d ∧ (∑ a ∈ side q P d, w a) < d)) ≤ d := by
    by_cases h : (∑ a ∈ side q P d, w a) < d
    · simpa [h,bit,← sum_filter] using (show (∑ i, w i * bit (i ∈ side q P d)) ≤ d by
        simpa [bit,← sum_filter] using h.le)
    simp [h,bit,hd]
  have hsmall := mul_le_of_le_one_right (sum_nonneg (s:=univ) (fun i _ =>
    mul_nonneg (hw i) (bit_nn (i ∈ side q P d ∧ (∑ a ∈ side q P d, w a) < d)))) hu
  have hh : bill w q (fun i j => missed w (fun a b => P b a) d j i) =
      bill q w (missed w (fun a b => P b a) d) := by
    unfold bill
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  rw [hh]
  linarith only [bill_missed w q P d hw ht hd,bill_missed q w (fun a b => P b a) d hq hu hd,
    hsmall.trans hlast]

end Barrier.Sign
