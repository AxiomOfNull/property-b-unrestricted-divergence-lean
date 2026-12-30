import Barrier.Draw
noncomputable section
namespace Barrier.Plant.Frame
open Finset ErdosAsymptotic.Grid Product
variable {V R Y C : Type} [Fintype V] [DecidableEq V] [Fintype Y] [Fintype C] [Fintype R]
  {g : Frame V R Y C} {a K α n u δ H b : ℝ}

def distances (g : Frame V R Y C) {n u : ℝ} (z : ↥(g.kept n u) × R) :=
  dist g.A g.r (g.A z.2)

namespace Chosen

theorem local_cap (h : g.Chosen a K α n u δ) (hb : 0 < b) (y : ↥(g.kept n u)) :
    (h.ν y).avg (fun i => capped h.ν g.distances b (y,i)) ≤ g.burden b y.val := by
  let S := g.s y.val
  have hp : 0 < ((g.rows y.val).card:ℝ) := by exact_mod_cast card_pos.mpr (h.pos y)
  apply le_of_mul_le_mul_left _ hp
  rw [show h.ν y = draw _ (h.pos y) by rfl,draw_sum]
  unfold burden expenses
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hh := (cap g.T g.A g.r h.nn hb hi).trans (covers _ _ _ h.nn hb _ _).1
  simp only [capped,size,total,squares,h.selected,distances]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh hp.le)
  unfold rows load
  ring

theorem global_cap (h : g.Chosen a K α n u δ) (hb : 0 < b) :
    (h.π.joint h.ν).avg (capped h.ν g.distances b) ≤ K/δ*n^2 := by
  rw [Law.joint_avg]
  have hc := (h.toValid.reweight (h.hd.trans_le h.enough) _ (g.burden b)
    (fun _ => nonneg _ _ _ _ h.nn hb) (h.local_cap hb)).trans (h.cost hb)
  rw [div_mul_eq_mul_div,le_div_iff₀' h.hd,mul_comm K]
  exact (mul_le_mul_of_nonneg_right h.enough (h.π.nonneg fun y =>
    (h.ν y).nonneg fun i => cap_nn _ _ hb.le _)).trans hc

theorem directed (h : g.Chosen a K α n u δ) (E : R → Finset V)
    (hf : ∀ i j, E i \ E j ⊆ g.A i \ g.A j)
    (hw : ∀ i j, ∑ v ∈ g.A i, g.r v ≤ (∑ v ∈ g.A j, g.r v) + n/H) :
    Directed h.π h.ν (fun _ => E) g.distances n H (K/δ) := by
  refine ⟨h.density_one,?_,?_,fun _ hb => h.global_cap hb⟩
  · intro z i hi
    rw [h.selected] at hi
    exact (Nat.cast_le.mpr (card_le_card (hf i z.2))).trans
      (ds _ _ h.speed _ _)
  · intro z i hi
    rw [h.selected] at hi
    have hh := hw z.2 i
    have sum_sdiff_inter (X Y : Finset V) (f : V → ℝ) :
        (∑ v ∈ X \ Y, f v) + ∑ v ∈ X ∩ Y, f v = ∑ v ∈ X, f v := by
      have he : X \ (X ∩ Y) = X \ Y := by ext v; simp
      simpa only [he] using sum_sdiff (f:=f) (show X ∩ Y ⊆ X from inter_subset_left)
    have h₁ := sum_sdiff_inter (g.A z.2) (g.A i) g.r
    have h₂ := sum_sdiff_inter (g.A i) (g.A z.2) g.r
    rw [inter_comm] at h₂
    refine (Nat.cast_le.mpr (card_le_card (hf z.2 i))).trans
      ((ds _ _ h.speed _ _).trans ?_)
    unfold distances dist
    linarith

end Chosen
end Barrier.Plant.Frame
