import Barrier.Financing
import Barrier.WeightedBill

noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid Restrict Real Arena
open scoped Classical
variable {V I W : Type} [DecidableEq V] [Fintype V] [Fintype I] [Fintype W]

variable (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R j₀ lo hi : ℕ} [NeZero (size n k)]
    {A K α m g η X B p d ε : ℝ}

def speedBill (i j : I) := 1 + q.R*bit (S.mark i j)
def duo (f : I → I → ℝ) := Sign.bill (S.side q.z (!c)).w (S.side q.z c).w f

theorem speed_nn (i j : I) : 0 ≤ speedBill S q i j :=
  add_nonneg zero_le_one (mul_nonneg (zero_le_one.trans q.speed) (bit_nn _))

theorem pay_speed (hs : Pruned q S A n η X B g) : duo S q c (speedBill S q) ≤ 161 := by
  have h₁ := Sign.bill_one (S.side q.z (!c)).w (S.side q.z c).w (S.side q.z (!c)).nn
    (hs.reduced.total_lt (!c)).le (hs.reduced.total_lt c).le
  have he : duo S q c (fun i j => bit (S.mark i j)) = S.penalty q := by
    unfold duo Sign.bill Board.penalty
    cases c
    · rfl
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have hmark : S.mark j i = S.mark i j := by
      simp only [Board.mark,and_comm (a:=_ ∈ S.edge j) (b:=_ ∈ S.edge i)]
    dsimp only [Bool.not_true]
    rw [hmark]
    exact congrArg (· * bit (S.mark i j)) (mul_comm _ _)
  have h₂ := mul_le_mul_of_nonneg_left (he.le.trans hs.reduced.shared) (zero_le_one.trans q.speed)
  rw [mul_left_comm q.R 160,mul_comm q.R q.θ,q.mean,mul_one] at h₂
  unfold duo speedBill
  rw [Sign.bill_add,Sign.bill_scale]
  exact (add_le_add h₁ h₂).trans (by norm_num)

def heavyRow (n α : ℝ) (i : I) := 16*α*n ≤ q.R*(S.one i+S.two i)
def localCharge (n α : ℝ) (j₀ : ℕ) (i j : I) :=
  q.R*bit (heavyRow S q n α i) + rebate j₀ α*speedBill S q i j

theorem heavy_price (hs : Pruned q S A n η X B g) (ha : 0 < α) :
    duo S q c (localCharge S q n α j₀) ≤
      q.R*(5/2*exp (25/2-α*X)+80*X/(16*α*B)) + rebate j₀ α*161 := by
  have ht := hs.protected_mass (!c) (16*α) (by positivity)
  rw [show 16*α*X/16 = α*X by ring] at ht
  have hr := zero_le_one.trans q.speed
  have hb : 0 ≤ rebate j₀ α := by unfold rebate wide;positivity
  unfold duo localCharge
  rw [Sign.bill_add,Sign.bill_scale,Sign.bill_scale,Sign.bill_first]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ hr) (mul_le_mul_of_nonneg_left (pay_speed S q c hs) hb)
  exact (mul_le_of_le_one_right (sum_nonneg fun i _ =>
    mul_nonneg ((S.side q.z (!c)).nn i) (bit_nn _)) (hs.reduced.total_lt c).le).trans ht

theorem speed_contact {v : V} {i j : I} (hr : q.R = (R:ℝ))
    (hc : S.edge j ∩ S.edge i = {v}) :
    (speed S.fresh R v:ℝ) ≤ speedBill S q i j := by
  by_cases hv : v ∈ S.fresh
  · simp only [speed,if_pos hv,Nat.cast_one,speedBill]
    exact le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans q.speed) (bit_nn _))
  obtain ⟨hj,hi⟩ := mem_inter.mp (show v ∈ S.edge j ∩ S.edge i by rw [hc];simp)
  simp only [speed,if_neg hv,speedBill,bit_pos (show S.mark i j from ⟨v,hv,hi,hj⟩),hr,mul_one]
  linarith

theorem local_nn (ha : 0 ≤ α) (i j : I) : 0 ≤ localCharge S q n α j₀ i j :=
  add_nonneg (mul_nonneg (zero_le_one.trans q.speed) (bit_nn _))
    (mul_nonneg (by unfold rebate wide;positivity) (speed_nn _ _ _ _))

end Barrier.Factory
