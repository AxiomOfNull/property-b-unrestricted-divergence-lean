import Barrier.BlocksV

noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid Restrict Real Arena
open scoped Classical
variable {V I W : Type} [DecidableEq V] [Fintype V] [Fintype I] [Fintype W]

variable (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R j₀ lo hi : ℕ} [NeZero (size n k)]
    {A K α m g η X B p d ε : ℝ}

open Sign
variable (σ : Screen (I × I) W (kernel (pairBias S) univ)) {z : W → V → Bool}


open Plant Series
def dual : Sign.Screen (I × I) W (kernel (biases (freshSet S) (freshSet S) (-(47/50))) univ) :=
  {σ with gram := fun i j => (σ.gram i j).trans (by
    have he (x : I × I) : pairBias S x = biases (freshSet S) (freshSet S) (-(47/50)) x := by
      ext v
      unfold pairBias biasPair biases freshSet Sign.tilt
      ring
    unfold kernel;rw [he,he])}

theorem rectangles (hs : Pruned q S A n η X B g) (hz : Full (pairBias S) σ z) (hd : 0 < d) :
    Plant.Frame.Chosen.energy (blockF S q rows c σ d) (S.side q.z (!c)).w
      (freshSet S) (log 1.1) ≤ energyCap (d^2) d ∧
    Plant.Frame.Chosen.energy (blockE S q rows c σ d) (S.side q.z c).w
      (freshSet S) (log 1.1) ≤ energyCap (d^2) d := by
  have hw := (S.side q.z (!c)).nn
  have hq := (S.side q.z c).nn
  have ht := (hs.reduced.total_lt (!c)).le
  have hu := (hs.reduced.total_lt c).le
  have hn := likelihood_nn S σ hz
  constructor
  · exact chosen_energy _ _ (relation S q rows c σ d) (freshSet S) hw hq ht hu
      (by norm_num : (-(47/50):ℝ)^2 ≤ 1) (by norm_num) (sq_pos_of_pos hd) hd
      (fun _ _ h => rel_overlap S q rows c σ h) (dual S σ) hn (fun _ _ h => h.2.2.2)
  refine chosen_energy _ _ (fun j i => relation S q rows c σ d i j) (freshSet S) hq hw hu ht
    (by norm_num : (-(-(47/50)):ℝ)^2 ≤ 1) (by norm_num) (sq_pos_of_pos hd) hd
    (fun i j h => by rw [inter_comm];exact rel_overlap S q rows c σ h)
    (Sign.transpose (freshSet S) (dual S σ)) (fun i => hn i.swap) ?_
  intro i j h
  have he : clear (Sign.transpose (freshSet S) (dual S σ)) (S.side q.z c).w
      (S.side q.z (!c)).w = test S q c σ := by
    ext x;exact clear_swap σ _ _ x
  rw [he]
  exact h.2.2.2

end Barrier.Factory
