import Barrier.GridPrice

noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Real Restrict
variable (S : Board V I) (q : Rates) (c : Bool) (E F : Finset I)
    {n k U T R : ℕ} [NeZero (size n k)] {A η X B g : ℝ}

variable {K m : ℝ} {l : ℕ}

theorem normalized_prob (hp : 0 < part S q c E) (P : ↥E → Prop) :
    prob (law S q c E hp) P = (∑ i : ↥E, (S.side q.z c).w i * bit (P i))/part S q c E := by
  simp only [prob,Law.avg,law,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun i _ => by ring

theorem marginals (hs : Pruned q S A n η X B g) (hm : 0 < m) (hl : m ≤ part S q c E) :
    (∀ v, prob (law S q c E (hm.trans_le hl)) (fun i => v ∈ projected S E i) ≤ (X/m)/n) ∧
    (∀ v w, v ≠ w → prob (law S q c E (hm.trans_le hl))
      (fun i => v ∈ projected S E i ∧ w ∈ projected S E i) ≤ (B/m)/(n:ℝ)^2) := by
  constructor
  · intro v
    rw [normalized_prob,div_right_comm X]
    exact div_le_div₀ (by rw [← hs.scale.point];exact q.point.le) (hit_point S q c E hs v) hm hl
  intro v w hv
  rw [normalized_prob,div_right_comm B]
  exact div_le_div₀ (by rw [← hs.scale.pair];exact q.dpos.le) (hit_two S q c E hs v w hv) hm hl

theorem sharing (hs : Pruned q S A n η X B g) (hm : 0 < m) (hl : m ≤ part S q (!c) F)
    (hk : scaleCost A l*160 ≤ K*m) :
    (∑ i : ↥E, prior S q c E l A i *
      prob (law S q (!c) F (hm.trans_le hl)) (fun j => S.mark i j)) ≤ K*η := by
  let d := part S q (!c) F
  have hd : 0 < d := hm.trans_le hl
  have he : 0 < η := q.positive.trans_le hs.scale.upper
  have hb : 0 ≤ scaleCost A l := by unfold scaleCost;positivity
  have hn : 0 ≤ K := nonneg_of_mul_nonneg_left ((by positivity : 0 ≤ scaleCost A l * 160).trans hk) hm
  rw [← mul_le_mul_iff_left₀ hd,sum_mul]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (restricted_penalty S q c E F hs) hb).trans ?_)
  · rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [normalized_prob,prior]
    change _ * (_ / d) * d ≤ _
    rw [mul_assoc _ (_ / d),div_mul_cancel₀ _ hd.ne',mul_assoc]
    exact le_of_eq (by simp only [mul_sum,mul_assoc])
  calc
    _ = scaleCost A l * 160 * η := by ring
    _ ≤ K * d * η := mul_le_mul_of_nonneg_right
      (hk.trans (mul_le_mul_of_nonneg_left hl hn)) he.le
    _ = _ := by ring

end Barrier.Factory
