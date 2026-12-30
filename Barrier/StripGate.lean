import Barrier.SpeedSum

noncomputable section
namespace Barrier.ShortCut
open Finset ErdosAsymptotic.Grid Real Plant
open scoped Classical
variable {V I C : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Rows Factory Restrict
variable (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R l : ℕ} [NeZero (size n k)] {a A η X B g : ℝ}



variable {s t : ℕ} {F : Finset V} {d : ℝ}

def lengthCost (l : ℕ) := 3*((l:ℝ)+1)
def pairCost (A : ℝ) (l : ℕ) := 2*A^2*exp (3+4*((l:ℝ)+2))

theorem strip_gate (h : Fits n k U T R) (hs : s ≤ span k U T)
    (hw : t ≤ s+(l+1)*(100*k)) (v : V) (hv : v ∈ F) :
    let M := run n k U R S (rows c) (span k U T) 0
    probAt (gate M F s) v (fun x => M.time v x ≤ t) ≤
      lengthCost l / n * (speed S.fresh R v:ℝ) := by
  intro M
  let r := speed S.fresh R v
  let b := Factory.base n k U r
  let D := size n k
  have h₀ := window S (rows c) (span k U T) 0 h
  have hp : 0 < r := speed_pos _ h.nonzero _
  have hb : b+r*s ≤ D := by
    have hh : 3*(b+r*span k U T) ≤ 2*D := h₀.upper v
    have := Nat.mul_le_mul_left r hs
    omega
  have hu : 1/3 ≤ pr (gate M F s v) := by
    have hx := pr_split (fun _ : Fin D => True) (fun u => M.time v u ≤ s)
    simp only [true_and,not_le,show pr (fun _ : Fin D => True) = 1 by simp [pr,bit]] at hx
    rw [show gate M F s v = (fun u => s < M.time v u) by ext;simp [gate,hv]]
    linarith only [hx,(h₀.margin (Nat.zero_le _) hs v).2]
  have hn := h.pos
  have hk := h.fine
  have hy : pr (fun x => gate M F s v x ∧ M.time v x ≤ t) ≤
      (r:ℝ)*((l:ℝ)+1)/n := by
    refine le_trans (pr_mono (B:=@Clock.segment D b r s ((l+1)*(100*k)))
      (fun x hx => ⟨hx.1 hv,hx.2.trans hw⟩)) ?_
    rw [Clock.mass hp hb]
    refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _))
      (Nat.cast_nonneg _)).trans_eq ?_
    unfold D size;push_cast;field_simp
  apply (div_le_iff₀ (by linarith : 0 < pr (gate M F s v))).mpr
  refine hy.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hu (by unfold lengthCost;positivity)))
  unfold lengthCost r
  exact le_of_eq (by ring)

end Barrier.ShortCut
