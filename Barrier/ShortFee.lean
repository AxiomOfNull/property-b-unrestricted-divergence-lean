import Barrier.ShortPair

noncomputable section
namespace Barrier.ShortCut
open Finset ErdosAsymptotic.Grid Real Plant
open scoped Classical
variable {V I C : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Rows Factory Restrict
variable (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R l : ℕ} [NeZero (size n k)] {a A η X B g : ℝ}



variable {s t : ℕ} {F : Finset V} {d : ℝ}


def fee (n a d : ℝ) (l : ℕ) (i j : I) :=
  20*a*(lengthCost l)^2*speedBill S q i j +
    (2*(lengthCost l)^2+1/d)*(q.R*bit (heavyRow S q n a i))

theorem fee_nn (ha : 0 < a) (hd : 0 < d) (i j : I) :
    0 ≤ fee S q n a d l i j :=
  add_nonneg (mul_nonneg (by positivity) (speed_nn _ _ _ _))
    (mul_nonneg (by positivity) (mul_nonneg (zero_le_one.trans q.speed) (bit_nn _)))

theorem fee_bound (hs : Pruned q S A n η X B g) (ha : 0 < a) (hd : 0 < d) (l : ℕ) :
    duo S q c (fee S q n a d l) ≤ 20*a*(lengthCost l)^2*161 +
      (2*(lengthCost l)^2+1/d) *
        (q.R*(5/2*exp (25/2-a*X)+80*X/(16*a*B))) := by
  have ht := hs.protected_mass (!c) (16*a) (by positivity)
  rw [show 16*a*X/16 = a*X by ring] at ht
  unfold duo fee
  rw [Sign.bill_add,Sign.bill_scale,Sign.bill_scale,Sign.bill_scale,Sign.bill_first]
  refine add_le_add (mul_le_mul_of_nonneg_left (pay_speed S q c hs) (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans q.speed)) (by positivity))
  exact (mul_le_of_le_one_right (sum_nonneg fun i _ =>
    mul_nonneg ((S.side q.z (!c)).nn i) (bit_nn _)) (hs.reduced.total_lt c).le).trans ht

theorem fee_contact (hs : Pruned q S A n η X B g) (hr : q.R = (R:ℝ))
    (ha : 0 < a) (hd : 0 < d) {i j : I} {v : V} (hv : S.edge j ∩ S.edge i = {v}) :
    let M := run n k U R S (rows c) (span k U T) 0
    toll a (lengthCost l) d (excess M (speed S.fresh R) (S.edge i) n a) *
      (speed S.fresh R v:ℝ) ≤ fee S q n a d l i j := by
  intro M
  have hq : (speed S.fresh R v:ℝ) ≤ q.R := by
    rw [hr]
    exact Nat.cast_le.mpr (speed_le _ (by exact_mod_cast
      (show (0:ℝ) < R by rw [← hr];exact zero_lt_one.trans_le q.speed)) v)
  have he : excess M (speed S.fresh R) (S.edge i) n a = heavyRow S q n a i := by
    unfold excess velocity heavyRow
    rw [show M.fresh = S.fresh from rfl,protected_sum S q hs.reduced.sound hr]
  rw [toll,he,add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (speed_contact S q hr hv) (by positivity)) ?_
  rw [mul_comm (bit _),mul_assoc,mul_comm (bit _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq (bit_nn _)) (by positivity)

end Barrier.ShortCut
