import Barrier.NormalizeGrid
noncomputable section
namespace Barrier.Plant
open Finset ErdosAsymptotic.Grid Product
variable {R : Type} [Fintype R] {s : Finset R}

def draw (s : Finset R) (hs : s.Nonempty) : Law R where
  p i := bit (i ∈ s) / s.card
  nn i := div_nonneg (bit_nn _) (by positivity)
  unit := by
    classical
    have hp : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr hs
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul,Array.sum_member,mul_inv_cancel₀ hp.ne']

theorem draw_support (hs : s.Nonempty) (i : R) :
    0 < (draw s hs).p i ↔ i ∈ s := by
  have hp : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  by_cases hi : i ∈ s
  · simp [draw,hi,bit,hp]
  · simp [draw,hi,bit]

theorem draw_active (hs : s.Nonempty) : active (draw s hs) = s := by
  ext i
  simp [active,draw_support]

theorem draw_sum (hs : s.Nonempty) (f : R → ℝ) :
    (s.card:ℝ) * (draw s hs).avg f = ∑ i ∈ s, f i := by
  classical
  have hp : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  rw [Law.avg,mul_sum]
  conv_rhs => rw [show s = univ.filter (· ∈ s) by simp, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s <;> simp [draw,hi,bit,hp.ne']

namespace Frame
variable {V Y C : Type} [Fintype V] [DecidableEq V] [Fintype Y] [Fintype C]
  {g : Frame V R Y C} {a K α n u δ : ℝ}

structure Chosen (g : Frame V R Y C) (a K α n u δ : ℝ) : Prop extends g.Valid a K α n where
  hn : 0 < n
  many : 1 < α*n
  hu : 0 < u
  small : u ≤ 1
  hd : 0 < δ
  enough : δ ≤ g.mass n u

namespace Chosen
variable (h : g.Chosen a K α n u δ)
def π (h : g.Chosen a K α n u δ) := h.toValid.law (h.hd.trans_le h.enough)

omit [Fintype R] in
theorem value (y : ↥(g.kept n u)) : u^4 ≤ g.val y.val := (in_kept _ |>.mp y.property).2

omit [Fintype R] in
theorem pos (h : g.Chosen a K α n u δ) (y : ↥(g.kept n u)) :
    (g.rows y.val).Nonempty :=
  h.active h.many ((pow_pos h.hu 4).trans_le (value y))

def ν (h : g.Chosen a K α n u δ) (y : ↥(g.kept n u)) := draw _ (h.pos y)

theorem selected (h : g.Chosen a K α n u δ) (y : ↥(g.kept n u)) :
    active (h.ν y) = g.rows y.val := draw_active _

theorem density_one (h : g.Chosen a K α n u δ) (y : ↥(g.kept n u)) (i : R)
    (hi : 0 < (h.ν y).p i) : 1 ≤ size h.ν y * (h.ν y).p i := by
  have hpos : 0 < ((g.rows y.val).card:ℝ) := by exact_mod_cast card_pos.mpr (h.pos y)
  have hi' := (draw_support (h.pos y) i).mp hi
  rw [size,h.selected]
  simp [ν,draw,bit,hi',hpos.ne']

end Chosen
end Frame
end Barrier.Plant
