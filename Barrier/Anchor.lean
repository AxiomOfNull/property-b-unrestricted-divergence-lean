import Barrier.Draw
noncomputable section
namespace Barrier.Plant.Frame.Chosen
open Finset ErdosAsymptotic.Grid Product
variable {V R Y C : Type} [Fintype V] [DecidableEq V] [Fintype Y] [Fintype C] [Fintype R]
  {g : Frame V R Y C} {a K α n u δ : ℝ}

def factor (δ u : ℝ) := 1 / (δ * (u/2)^2)

theorem probability (h : g.Chosen a K α n u δ) (i : R) (hi : i ∈ g.T) :
    h.π.avg (fun y => (h.ν y).p i) ≤ factor δ u * g.w i := by
  have hn := h.hn
  have hd := h.hd
  have hu := h.hu
  have hb : 0 < n^2 := by positivity
  let B := n^2*(u/2)^2
  let l y := bit (g.A i ⊆ g.s y) * bill g.T g.A g.r (n^2) (g.s y) i
  have hl (y) : 0 ≤ l y := mul_nonneg (bit_nn _) (bill_nn _ _ _ h.nn hb _ _)
  have hh (y : ↥(g.kept n u)) : B * (h.ν y).p i ≤ l y.val := by
    by_cases hy : i ∈ g.rows y.val
    · have hp : 0 < ((g.rows y.val).card:ℝ) := by exact_mod_cast card_pos.mpr (h.pos y)
      have he : (h.ν y).p i = 1/((g.rows y.val).card:ℝ) := by
        simp [ν,draw,hy,bit]
      rw [he,← mul_div_assoc,mul_one,div_le_iff₀ hp]
      have hz := lower g.T g.A g.r (g.s y.val) h.speed hn hu.le h.small h.size
        ((in_kept _).mp y.property).1 i hy
      unfold l
      rw [bit_pos (mem_filter.mp hy).2,one_mul,mul_comm]
      exact hz.trans (mul_le_mul_of_nonneg_left (covers _ _ _ h.nn hb _ _).1 (by positivity))
    · have he : (h.ν y).p i = 0 := by simp [ν,draw,hy,bit]
      rw [he,mul_zero]; exact hl _
  have hmain := (h.toValid.reweight (h.hd.trans_le h.enough) _ _ hl hh).trans (h.paid _ hb i hi)
  rw [Law.mul] at hmain
  change g.mass n u * (B*h.π.avg (fun y => (h.ν y).p i)) ≤ _ at hmain
  have hz := h.π.nonneg (fun y => (h.ν y).nn i)
  have hz' := (mul_le_mul_of_nonneg_right h.enough
    (mul_nonneg (show 0 ≤ B by unfold B; positivity) hz)).trans hmain
  apply le_of_mul_le_mul_left _ (by positivity : 0 < δ*B)
  rw [mul_assoc]
  refine hz'.trans_eq ?_
  unfold B factor
  field_simp

theorem dominated (h : g.Chosen a K α n u δ) (f : R → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (h.π.joint h.ν).avg (fun z => f z.2) ≤ factor δ u * ∑ i ∈ g.T, g.w i * f i := by
  classical
  have he (y) : (h.ν y).avg f = ∑ i ∈ g.T, (h.ν y).p i * f i := by
    symm
    refine sum_subset (subset_univ _) fun i _ hi => ?_
    have ht : i ∉ g.rows y.val := fun hh => hi (mem_filter.mp hh).1
    simp [ν,draw,bit,ht]
  rw [Law.joint_avg]
  simp_rw [he]
  rw [Law.sum _ _ (fun y i => (h.ν y).p i * f i),mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [Law.mul',← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.probability i hi) (hf i)

end Barrier.Plant.Frame.Chosen
