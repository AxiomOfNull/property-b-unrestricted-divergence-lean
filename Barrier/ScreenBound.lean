import Barrier.ScreenEnergy

noncomputable section
namespace Barrier.Sign.Screen
open Finset ErdosAsymptotic.Grid ContactEstimates
variable {I X : Type} [Fintype X] [Fintype I] {G : I → I → ℝ}
    (s : Screen I X G) (w : I → ℝ)

theorem bound (A : X → Prop) {K ε : ℝ} (hK : 0 ≤ K) (he : 0 < ε)
    (hw : ∀ i, 0 ≤ w i) (hm : ∀ x, A x → s.mass w x ≤ K)
    (hg : ∀ i, 0 < w i → ε ≤ (s.p i).avg (fun x => bit (A x))) :
    score G w ≤ K*(∑ i, w i)/ε^2 := by
  let D := s.potential w
  let d i := ∑ j, w j * G i j
  have hu (i) :
      ε^2 * (w i * (d i)^2) ≤
        w i * (s.p i).avg (fun x => bit (A x)^2 * (s.T x).avg (fun y => D y^2)) := by
    rw [mul_left_comm]
    rcases (hw i).eq_or_lt with hz|hz
    · rw [← hz,zero_mul,zero_mul]
    apply mul_le_mul_of_nonneg_left _ hz.le
    have h := s.compare i (fun x => bit (A x)) D
    dsimp only at h
    simp_rw [Law.mul (s.T _) (bit _ ^ 2)] at h
    have hd : ((s.p i).marginal s.T).avg D = d i := s.rep w i
    rw [hd] at h
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he.le (hg i hz) _)
      (sq_nonneg _)) h
  have hl := (sum_le_sum (s:=univ) fun i _ => hu i).trans
    (s.upper w A hK hm _ (fun _ => sq_nonneg _))
  rw [← mul_sum,show s.μ.avg (fun y => D y^2) = score G w from s.square w] at hl
  have hcs : score G w ^ 2 ≤ (∑ i, w i) * ∑ i, w i * (d i)^2 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => hw i)
      (fun i _ => mul_nonneg (hw i) (sq_nonneg _)) (fun i _ => by unfold d; exact le_of_eq (by ring))
  have hw' := sum_nonneg (s:=univ) (fun i _ => hw i)
  by_cases ht : 0 < score G w
  · rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ ht
    linarith only [mul_le_mul_of_nonneg_left hcs (sq_nonneg ε),mul_le_mul_of_nonneg_left hl hw']
  exact (not_lt.mp ht).trans (by positivity)

end Barrier.Sign.Screen
