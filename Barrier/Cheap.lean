import Barrier.FullRate

noncomputable section
namespace Barrier.ShortCut
open Finset ErdosAsymptotic.Grid Real Plant
open scoped Classical
variable {V I C : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Rows Factory Restrict
variable (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R l : ℕ} [NeZero (size n k)] {a A η X B g : ℝ}



variable {s t : ℕ} {F : Finset V} {d : ℝ}


open ErdosAsymptotic.Colour




def baseCost (A : ℝ) (l : ℕ) := pairCost A l * 20*(lengthCost l)^2*161

def coeff (A d a : ℝ) (l : ℕ) := pairCost A l * (2*(lengthCost l)^2+1/d)*variableCost a

theorem cheap (hs : Pruned q S A n η X B g) (ha : 0 < a) (hd : 0 < d)
    (hx : 0 < X) (hb : 0 < B) {e : ℝ} (he : (exp (-a*X)+X/B)/η < e)
    (hr : baseCost A l*a ≤ 1/32) (hv : coeff A d a l*e ≤ 1/32) :
    riskCost q A a d X B l ≤ 1/16 := by
  have hh := mul_le_mul_of_nonneg_left (varying_cap S q hs ha hx hb he)
    (show 0 ≤ pairCost A l*(2*(lengthCost l)^2+1/d) by unfold pairCost;positivity)
  unfold coeff at hv
  rw [← mul_assoc _ (variableCost _) _] at hh
  have h₁ := hh.trans hv
  unfold baseCost at hr
  unfold riskCost
  linarith only [hr,h₁]

theorem width_exists (ha : 0 < a) (hl : 0 < l) (A B : ℝ) :
    ∃ b : ℕ, 0 < b ∧ 4*(factor a B * scaleCost A l) ≤ (b:ℝ)*l*a := by
  obtain ⟨b,hb⟩ := exists_nat_gt (4*(factor a B*scaleCost A l)/((l:ℝ)*a))
  refine ⟨b+1,by omega,?_⟩
  rw [mul_assoc ((↑(b+1:ℕ)):ℝ)]
  exact (div_le_iff₀ (by positivity)).mp (hb.le.trans (by norm_num))

end Barrier.ShortCut
