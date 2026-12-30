import Barrier.Prior
import Barrier.DirectedGrid
import Barrier.PriceTest

noncomputable section
namespace Barrier.Plant.Frame
open Finset Product Real Series ErdosAsymptotic.Grid

variable {V R Y C : Type} [Fintype V] [DecidableEq V] [Fintype Y] [Fintype C] [Fintype R]
  {g : Frame V R Y C} {a K α n u δ η D H : ℝ}

structure Projected (g : Frame V R Y C) (E : R → Finset V) (Q : C → R → Prop)
    (a K α n η D H : ℝ) : Prop where
  inherited : ∀ i c, E i ∩ g.F c = g.A i ∩ g.F c
  size : ∀ i, ((E i).card:ℝ) ≤ n
  diff : ∀ i j, E i \ E j ⊆ g.A i \ g.A j
  regular : ∀ i j, (∑ v ∈ g.A i, g.r v) ≤ (∑ v ∈ g.A j, g.r v) + n/H
  anchored : Chosen.energy g.T g.w E a ≤ K
  marginal : ∀ v, ∑ i ∈ g.T, g.w i * bit (v ∈ E i) ≤ K*D/n
  cost : (∑ i ∈ g.T, g.w i * prob g.μ (fun c => Q c i)) ≤ K*η
  few : ∀ y c, g.P y c →
    ∑ i ∈ g.rows y, missed E (g.F c) i ≤
      η*(α*n) + ∑ i ∈ g.rows y, bit (Q c i)

namespace Chosen
variable {E : R → Finset V} {Q : C → R → Prop}

theorem yield (h : g.Chosen a K α n u δ) (p : g.Projected E Q a K α n η D H)
    (y : ↥(g.kept n u)) (c : C) (hc : g.P y.val c) :
    α*n ≤ yieldCount (h.ν y) E (g.F c) := by
  obtain ⟨B,hB,hh⟩ := h.contact y.val c hc
  refine hB.trans ?_
  rw [← Array.sum_member]
  refine sum_le_sum fun v _ => ?_
  by_cases hv : v ∈ B
  · obtain ⟨i,hi,he⟩ := hh v hv
    have hg : supported (h.ν y) E (g.F c) v :=
      ⟨i,(draw_support (h.pos y) i).mpr hi,by rw [inter_comm,p.inherited,he]⟩
    rw [bit_pos hv,bit_pos hg]
  rw [bit_neg hv]
  exact bit_nn _

theorem missed_bound (h : g.Chosen a K α n u δ) (p : g.Projected E Q a K α n η D H)
    (he : 0 < η) :
    h.π.avg (fun y => g.μ.avg (fun c =>
      bit (g.P y.val c)*misses h.ν E y (g.F c))) ≤ (1+factor δ u*K)*η := by
  let fee (y : ↥(g.kept n u)) c := (h.ν y).avg (fun i => bit (Q c i))
  have pt (y : ↥(g.kept n u)) (c) :
      bit (g.P y.val c)*misses h.ν E y (g.F c) ≤ η + fee y c := by
    by_cases hc : g.P y.val c
    · rw [bit_pos hc,one_mul,misses,rate,sub_sub_cancel]
      have hlen := h.length ((pow_pos h.hu 4).trans_le (value y))
      have hp : 0 < ((g.rows y.val).card:ℝ) := by exact_mod_cast card_pos.mpr (h.pos y)
      apply le_of_mul_le_mul_left _ hp
      unfold fee ν
      rw [mul_add,draw_sum,draw_sum,mul_comm _ η]
      exact (p.few y.val c hc).trans (add_le_add_left (mul_le_mul_of_nonneg_left hlen he.le) _)
    rw [bit_neg hc,zero_mul]
    exact add_nonneg he.le ((h.ν y).nonneg fun _ => bit_nn _)
  have hz := h.π.mono fun y => g.μ.mono (pt y)
  simp only [Law.add,Law.const] at hz
  rw [add_mul,one_mul]
  exact hz.trans (add_le_add_right (h.overlaps Q p.cost) _)

end Chosen
end Barrier.Plant.Frame
