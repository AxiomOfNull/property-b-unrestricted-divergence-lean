import Barrier.TerminalClock

noncomputable section
namespace Barrier.Close
open Rows Factory Finset ErdosAsymptotic.Grid Real Restrict ShortCut Arena
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
    {S : Board V I} {q : Rates} {rows : Bool → Finset I} {c : Bool}
    {n k U T R t u w j s J l : ℕ} [NeZero (size n k)] {A η X B g : ℝ}

theorem shortest {m d : ℕ} (hd : 0 < d) (hj : m ≤ J)
    (hdeep : s+1+4*m*d ≤ t) (ht : t ≤ 24*J*d)
    (he : j = min J ((t-(s+1))/(4*d))) :
    j ∈ Icc m J ∧ s+1+j*d ≤ t ∧ t ≤ s+reach j*d ∧ s ∈ Ico (t-reach j*d) t := by
  have hp : 0 < 4*d := by positivity
  have hm : m ≤ (t-(s+1))/(4*d) := by
    rw [Nat.le_div_iff_mul_le hp,show m*(4*d) = 4*m*d by ring];omega
  have hu : j ≤ (t-(s+1))/(4*d) := he ▸ min_le_right _ _
  rw [Nat.le_div_iff_mul_le hp,show j*(4*d) = 4*(j*d) by ring] at hu
  have hh : t ≤ s+reach j*d := by
    unfold reach
    by_cases h : j = J
    · subst J;rw [Nat.mul_assoc,Nat.add_mul,one_mul]
      rw [Nat.mul_assoc] at ht;omega
    have ha : (t-(s+1))/(4*d) < j+1 := by omega
    rw [Nat.div_lt_iff_lt_mul hp,show (j+1)*(4*d) = 4*((j+1)*d) by ring] at ha
    rw [Nat.mul_assoc];omega
  rw [mem_Icc,mem_Ico];omega

end Barrier.Close
