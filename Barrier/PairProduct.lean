import Barrier.TiltPair

noncomputable section
namespace Barrier.Rows
open Finset ErdosAsymptotic.Grid
open scoped Classical
variable {V R ι : Type} [Fintype V] [DecidableEq V] {D : ℕ} [NeZero D]
    (M : System V (Fin D) R) (F : Finset V)

open Triples Plant
variable {r b : V → ℕ} {n Q H e : ℝ} {L : ℕ} {hn : 0 < velocity r F}

open ErdosAsymptotic.Colour
variable {s t u j : ℕ}

open Sign
theorem split_product (s t w : ℕ) (E : Finset V) :
    ∏ v ∈ F ∪ (E \ F), pointPrice M F s t w v =
      (∏ v ∈ F, density M s t v)*exterior M w (E \ F) := by
  rw [prod_union disjoint_sdiff_self_right]
  exact congrArg₂ (· * ·) (prod_congr rfl fun v hv => if_pos hv)
    (prod_congr rfl fun v hv => if_neg (mem_sdiff.mp hv).2)

theorem split_dir (E : Finset V) (r : V → ℕ) :
    ∑ v ∈ F ∪ (E \ F), direction F r v = velocity r (E \ F)-velocity r F := by
  rw [sum_union disjoint_sdiff_self_right]
  have he (v) (hv : v ∈ F) : direction F r v = -(r v:ℝ) := by simp [direction,polarity,hv]
  have he' (v) (hv : v ∈ E \ F) : direction F r v = (r v:ℝ) := by simp [direction,polarity,(mem_sdiff.mp hv).2]
  rw [sum_congr rfl he,sum_congr rfl he',sum_neg_distrib]
  unfold velocity;ring

theorem split_charge (E : Finset V) (r : V → ℕ) (y : ℝ) :
    ∑ v ∈ F ∪ (E \ F), chargePair F E r y v = ((F ∩ E).card:ℝ)+y*velocity r (E \ F) := by
  rw [sum_union disjoint_sdiff_self_right]
  have he (v) (hv : v ∈ F) : chargePair F E r y v = if v ∈ E then 1 else 0 := by
    by_cases h : v ∈ E <;> simp [chargePair,hv,bit,h]
  have he' (v) (hv : v ∈ E \ F) : chargePair F E r y v = y*(r v:ℝ) :=
    if_neg (mem_sdiff.mp hv).2
  rw [sum_congr rfl he,sum_congr rfl he',← sum_filter,filter_mem_eq_inter,
    sum_const,nsmul_eq_mul,mul_one,← mul_sum];rfl

theorem Profile.pair {c x δ : ℝ} {z : V → Bool} (h : Profile M r c x z)
    (ht : Band M b r L) {w : ℕ} (hs : s ≤ w) (hw : w ≤ L)
    (htFresh : ∀ v ∈ M.fresh, r v = 1) (hc : |c| ≤ 49/50) (E : Finset V) (t : ℕ) (hd : |x+2*(s:ℝ)/D| ≤ δ) :
    (∏ v ∈ F, density M s t v)*exterior M w (E \ F) ≤
      (1/2:ℝ)^(F ∪ (E \ F)).card * Real.exp
       ((x+2*(s:ℝ)/D)*(velocity r (E \ F)-velocity r F)+
        50*(((F ∩ E).card:ℝ)+(2*(w:ℝ)/D-2*(s:ℝ)/D)*velocity r (E \ F))) *
      (likelihood (biasPair F E M.fresh c) z *
        Sign.factor (biasPair F E M.fresh c) (polarity F) δ z) := by
  rw [← split_product,← split_dir,← split_charge]
  apply shift_bound _ _ _ _ _ _ _ hd (bias_small F E M.fresh hc) (fun v => bias_zero F E M.fresh c)
  · intro v _
    by_cases hv : v ∈ M.fresh
    · right;unfold direction;rw [htFresh v hv,Nat.cast_one,mul_one]
    left;simp [biasPair,Sign.tilt,hv,bit]
  · intro v _
    have hy : 0 ≤ 2*(w:ℝ)/D-2*(s:ℝ)/D := sub_nonneg.mpr (by gcongr)
    unfold chargePair;split <;> [exact bit_nn _;positivity]
  exact Profile.local_bound M F h ht (hs.trans hw) hw hc E t

end Barrier.Rows
