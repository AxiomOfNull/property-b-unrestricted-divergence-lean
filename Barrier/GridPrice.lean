import Barrier.Deck

noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Real Restrict
variable (S : Board V I) (q : Rates) (c : Bool) (E F : Finset I)
    {n k U T R : ℕ} [NeZero (size n k)] {A η X B g : ℝ}

variable (l : ℕ)

def scaleCost (A : ℝ) (l : ℕ) := 36*(l:ℝ)*A^2*exp (4+2*(l:ℝ))
def prior (A : ℝ) (i : ↥E) := scaleCost A l * (S.side q.z c).w i
def timeMass (A : ℝ) (n k U t : ℕ) :=
  (l:ℝ)*(6*n/size n k * exp (centerCap n k U l t))*(A*sqrt n)*part S q c F


theorem balance (h : Fits n k U T R) (hA : 0 < A) (hs : Pruned q S A n η X B g)
    (hl : ∀ i ∈ F, S.live c i) (hp : 0 < part S q c F) (t : ℕ) (i : ↥F) :
    (l:ℝ)*(6*n/size n k * exp (centerCap n k U l t))*(1/2:ℝ)^(S.edge i).card =
      timeMass S q c F l A n k U t * (law S q c F hp).p i := by
  rw [unscale S hA h.pos hs (hl i i.property)]
  simp only [timeMass,law]
  field_simp

theorem scalar_cost (n D : ℕ) [NeZero D] {x y w a : ℝ} (hw : 0 ≤ w)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (he : x+y ≤ 4+2*(l:ℝ)) :
    (l:ℝ)*(6*n/D*exp x)*(A*sqrt n)*a * (A*sqrt n*w*exp y) * D ≤
      (n:ℝ)^2 * (scaleCost A l * w) / 6 := by
  have hd : (0:ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  calc
    _ = 6*(l:ℝ)*(n:ℝ)^2 * A^2 * w * a * exp (x+y) := by
      rw [Real.exp_add]
      field_simp
      linear_combination (l:ℝ) * n * A^2 * w * a *
        (sq_sqrt (by positivity : (0:ℝ) ≤ n))
    _ ≤ 6*(l:ℝ)*(n:ℝ)^2 * A^2 * w * 1 * exp (4+2*(l:ℝ)) := by gcongr
    _ = _ := by unfold scaleCost;ring

theorem pays (h : Fits n k U T R) (hA : 0 < A) (hs : Pruned q S A n η X B g)
    (hc : ∀ i ∈ E, S.live c i) (hg : 0 ≤ g) (hsmall : 2*((U:ℝ)+T)*g ≤ 1)
    (hf : ∀ i ∈ E, |velocity (speed S.fresh R) (S.edge i)-n| ≤ g*n)
    (limit : ℕ) (i : ↥E) {t : ℕ} (ht : t < span k U T) :
    timeMass S q (!c) F l A n k U t *
      ((1/2:ℝ)^(S.edge i).card * exp (∑ v ∈ S.edge i,
        delta (run n k U R (deck S E) univ (span k U T) limit) (t+1) v)) * size n k ≤
      (n:ℝ)^2 * prior S q c E l A i / 6 := by
  rw [unscale S hA h.pos hs (hc i i.property)]
  refine scalar_cost l _ _ ((S.side q.z c).nn _) (sum_nonneg fun _ _ =>
    (S.side q.z (!c)).nn _) (part_le S q (!c) F hs) ?_
  have h₀ := close (deck S E) univ limit h (show t+1 ≤ span k U T from ht) hg hsmall
    (S.edge i) (hf _ i.property)
  have hd := displacement h (s:=t) (t:=t+1) (l:=1) (by have := h.fine;omega)
  unfold centerCap
  push_cast at hd
  linarith only [hd,(abs_le.mp h₀).2]

end Barrier.Factory
