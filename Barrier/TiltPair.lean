import Barrier.Profile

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
def biasPair (E Fresh : Finset V) (c : ℝ) := Sign.tilt c (E ∩ Fresh) (F ∩ Fresh)
def polarity (v : V) : ℝ := if v ∈ F then -1 else 1
def direction (r : V → ℕ) (v : V) := polarity F v * (r v:ℝ)
def chargePair (E : Finset V) (r : V → ℕ) (y : ℝ) (v : V) :=
  if v ∈ F then bit (v ∈ E) else y * (r v:ℝ)

def pointPrice (s t w : ℕ) (v : V) :=
  if v ∈ F then density M s t v else prefixProb M w v

theorem bias_small (E Fresh : Finset V) {c : ℝ} (hc : |c| ≤ 49/50) (v : V) :
    |biasPair F E Fresh c v| ≤ 49/50 := by
  by_cases hu : v ∈ E ∩ Fresh <;> by_cases hv : v ∈ F ∩ Fresh <;>
    simp only [biasPair,Sign.tilt,bit,hu,hv,ite_false,ite_true] <;> norm_num [hc] <;>
      exact hc

theorem bias_zero (E Fresh : Finset V) (c : ℝ) {v : V} (hv : v ∉ F ∪ (E \ F)) :
    biasPair F E Fresh c v = 0 := by
  simp only [mem_union,mem_sdiff,not_or] at hv
  have he : v ∉ E := fun h => hv.2 ⟨h,hv.1⟩
  simp [biasPair,Sign.tilt,bit,hv.1,he]

theorem Profile.local_bound {c x : ℝ} {z : V → Bool} (h : Profile M r c x z)
    (ht : Band M b r L) (hs : s ≤ L) {w : ℕ} (hw : w ≤ L)
    (hc : |c| ≤ 49/50) (E : Finset V) (t : ℕ) (v : V) (hv : v ∈ F ∪ (E \ F)) :
    0 ≤ pointPrice M F s t w v ∧
    2*pointPrice M F s t w v ≤ 1+biasPair F E M.fresh c v*sign (z v)+
      (x+2*(s:ℝ)/D)*direction F r v +
      chargePair F E r (2*(w:ℝ)/D-2*(s:ℝ)/D) v := by
  have h₁ := Profile.through M h ht hs v
  have h₂ := Profile.through M h ht hw v
  have h₃ := suffix_eq M s v
  have h₄ := Band.density_le M ht hs t v
  unfold pointPrice direction polarity chargePair biasPair Sign.tilt
  by_cases hf : v ∈ F
  · rw [if_pos hf,if_pos hf,if_pos hf]
    refine ⟨density_nn _ _ _ _,?_⟩
    have hz : -(49/50:ℝ) ≤ c*sign (z v) := by
      have h' := abs_le.mp hc
      cases z v <;> simp [sign] <;> linarith
    by_cases ha : v ∈ M.fresh <;> by_cases he : v ∈ E <;>
      simp [hf,ha,he,bit] at h₁ ⊢ <;> linarith only [h₁,h₃,h₄,hz]
  have he := (mem_sdiff.mp ((mem_union.mp hv).resolve_left hf)).1
  rw [if_neg hf,if_neg hf,if_neg hf]
  refine ⟨pr_nn _,?_⟩
  by_cases ha : v ∈ M.fresh <;> simp [hf,ha,he,bit] at h₂ ⊢ <;> linarith only [h₂]

end Barrier.Rows
