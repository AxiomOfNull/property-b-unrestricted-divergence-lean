import Barrier.Protected
noncomputable section
namespace Barrier.Restrict
open Real Finset ErdosAsymptotic.Grid
variable {I : Type} [Fintype I] {η b d a z : ℝ} {S P L R : Node I} {H G H' G' : I → Prop}

/-- The portion available for width losses, pair costs and any further
nonnegative charges after reserving the common protected-contact cost. -/
def rest (η : ℝ) (S : Node I) (T : I → I → Prop) := S.extra - joint S T / (64*η)

theorem charge {T U : I → I → Prop} (he : 0 < η) {k : ℝ}
    (hj : avg η (joint P U) (joint L T) (joint R T) ≤ joint S T + 64*η*k)
    (hr : avg η (rest η P U) (rest η L T) (rest η R T) ≤ rest η S T + k) :
    avg η P.extra L.extra R.extra ≤ S.extra + 2*k := by
  have heq : avg η (rest η P U) (rest η L T) (rest η R T) =
      avg η P.extra L.extra R.extra - avg η (joint P U) (joint L T) (joint R T)/(64*η) := by
    unfold rest avg; ring
  have hh := div_le_div_of_nonneg_right hj (show 0 ≤ 64*η by positivity)
  rw [add_div,mul_div_cancel_left₀ _ (by positivity : 64*η ≠ 0)] at hh
  rw [heq,rest] at hr
  linarith

theorem single_step (hp : Single H S.pos P.pos L.pos R.pos)
    (hn : Single H' S.neg P.neg R.neg L.neg)
    (h₁ : total S.pos ≤ 1) (h₂ : total S.neg ≤ 1)
    (hz : z = max (through S.pos H) (through S.neg H') / 2)
    (h₃ : 0 < z) (h₄ : 4*η*b ≤ z) (he : 0 < η) (he' : η ≤ 1)
    (T : I → I → Prop)
    (hrest : avg η (rest η P (fun i j => T i j ∨ H i ∧ H' j)) (rest η L T) (rest η R T)
       ≤ rest η S T + z^2/2) :
    Step η b z S P L R := by
  apply single_query hp hn h₁ h₂ hz h₃ h₄
  rw [show z^2 = 2*(z^2/2) by ring]
  refine charge he ((single_mark hp hn he.le he' T).trans ?_) hrest
  have h₅ : 0 ≤ through S.neg H' := sum_nonneg fun j _ => mul_nonneg (S.neg.nn j) (bit_nn _)
  have h₆ : through S.pos H ≤ 2*z := by rw [hz];linarith [le_max_left (through S.pos H) (through S.neg H')]
  have h₇ : through S.neg H' ≤ 2*z := by rw [hz];linarith [le_max_right (through S.pos H) (through S.neg H')]
  have h₈ := mul_le_mul h₆ h₇ h₅ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left h₈ he.le, mul_nonneg he.le (sq_nonneg z)]

theorem pair_step (hp : Pair H G S.pos P.pos L.pos R.pos)
    (hn : Pair H' G' S.neg P.neg R.neg L.neg) (h₁ : total S.pos ≤ 1) (h₂ : total S.neg ≤ 1)
    (hd : 0 ≤ d) (hl : d ≤ through S.pos (fun i => H i ∧ G i) +
      through S.neg (fun i => H' i ∧ G' i))
    (he : 0 < η) (he' : η ≤ 1)
    (hA : through S.pos H ≤ a) (hB : through S.pos G ≤ a)
    (hC : through S.neg H' ≤ a) (hD : through S.neg G' ≤ a)
    (hpair : a^2 ≤ η*d) (T : I → I → Prop)
    (hrest : avg η (rest η P (fun i j => T i j ∨ H i ∧ H' j ∨ G i ∧ G' j))
       (rest η L T) (rest η R T) ≤ rest η S T + d/4) :
    Step η b 0 S P L R := by
  apply pair_query hp hn h₁ h₂ hd hl
  rw [show d/2 = 2*(d/4) by ring]
  refine charge he ((pair_mark hp hn he.le he' T).trans ?_) hrest
  have h₅ : 0 ≤ through S.neg (touched H' G') :=
    sum_nonneg fun j _ => mul_nonneg (S.neg.nn j) (bit_nn _)
  have h₆ := touch_size _ hC hD
  have h₇ := mul_le_mul (touch_size _ hA hB) h₆ h₅ (h₅.trans h₆)
  linarith only [hpair,h₇]

end Barrier.Restrict
