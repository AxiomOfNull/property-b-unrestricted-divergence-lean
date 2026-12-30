import Barrier.GatherCosts

noncomputable section
namespace Barrier.Close
open Rows Factory Finset ErdosAsymptotic.Grid Real Restrict ShortCut Arena
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
    {S : Board V I} {q : Rates} {rows : Bool → Finset I} {c : Bool}
    {n k U T R t u w j s J l : ℕ} [NeZero (size n k)] {A η X B g : ℝ}

theorem one_fee {a d w r : ℝ} (hd : 0 < d) (hw : 0 < w) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hm : boost*w*a/d ≤ wide j) :
    boost*r*w/d * (1/w + boost*a/d) ≤ 80200*((j:ℝ)+1)*r/d := by
  calc
    _ = (1+boost*w*a/d)*(boost*r/d) := by field_simp
    _ ≤ (1+wide j)*(boost*r/d) :=
      mul_le_mul_of_nonneg_right (by linarith) (by unfold boost;positivity)
    _ ≤ _ := by
      unfold boost wide
      rw [← mul_div_assoc,div_le_div_iff_of_pos_right hd]
      nlinarith only [hr, mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hr]

theorem singleton_inside {b r : V → ℕ} {M : System V (Fin (size n k)) I} {F : Finset V} {v : V}
    (h : Fits n k U T R) (ht : Band M b r (span k U T)) (hv : v ∈ F)
    (hf : velocity r F ≤ 2*n) (hj : 1 ≤ j) (hu : s+1+j*(100*k) ≤ span k U T) :
    pr (Caught M F s t (s+1+j*(100*k)) l {v}) ≤
      ((4/3:ℝ)^l * (∏ v ∈ F, density M s t v)) * (80200*((j:ℝ)+1)*(r v:ℝ)/size n k) := by
  let u := s+1+j*(100*k)
  have hs : s < u := by unfold u;omega
  have hk : ({v} : Finset V) ⊆ F := singleton_subset_iff.mpr hv
  have hh := catch_fixed M F (t:=t) (j:=l) ht hs hu hk
  have h₁ := fee_sum F (size n k) s u r hk
  rw [card_singleton,Nat.cast_one] at h₁
  rw [prod_singleton,mul_assoc (∏ v ∈ F, _),← mul_assoc] at hh
  have hd : (0:ℝ) < size n k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hw : 0 < Rows.width s u := by unfold Rows.width;exact_mod_cast Nat.sub_pos_of_lt hs
  have hp := prod_nonneg (s:=F) fun v _ => density_nn M s t v
  have hm := (front_bound h hj le_rfl hf s).1
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (mul_le_mul_of_nonneg_left h₁ (by unfold labelFee boost;positivity)).trans
    (one_fee hd hw (Nat.cast_nonneg _) (by unfold velocity;positivity) hm)

end Barrier.Close
