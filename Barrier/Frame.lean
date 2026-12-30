import Barrier.Retain

noncomputable section
namespace Barrier.Plant
open Finset ErdosAsymptotic.Grid Series Real

/-- A common finite sample space Y. Columns F are already projected to
fresh vertices, but rows retain their full sets for both potentials. -/
structure Frame (V R Y C : Type) [Fintype C] where
  T : Finset R
  A : R → Finset V
  r : V → ℝ
  s : Y → Finset V
  ρ : Y → ℝ
  w : R → ℝ
  μ : Law C
  F : C → Finset V
  P : Y → C → Prop

namespace Frame
variable {V R Y C : Type} [Fintype V] [DecidableEq V] [Fintype Y] [Fintype C]
  (g : Frame V R Y C)

def rows (y : Y) := ready g.T g.A (g.s y)
def val (y : Y) := prob g.μ (g.P y)
def kept (n u : ℝ) := by
  classical exact univ.filter fun y => Keep g.T g.A (g.s y) n u (g.val y)
def burden (b : ℝ) (y : Y) := expenses g.T g.A g.r (g.s y) b

structure Valid (a K α n : ℝ) : Prop where
  speed : ∀ v, 1 ≤ g.r v
  mass : ∀ y, 0 ≤ g.ρ y
  prior : ∀ i ∈ g.T, 0 ≤ g.w i
  total : ∑ i ∈ g.T, g.w i ≤ K
  size : ∀ i ∈ g.T, ((g.A i).card:ℝ) ≤ n
  paid : Paid g.T g.A g.r g.s g.ρ g.w n
  centers : SelfBound g.μ g.F a K
  contact : ∀ y c, g.P y c → Contacts g.T g.A (g.s y) (g.F c) α n

variable {g} {a K α n u b : ℝ}

theorem Valid.nn (h : g.Valid a K α n) (v) : 0 ≤ g.r v := zero_le_one.trans (h.speed v)

theorem Valid.cost (h : g.Valid a K α n) (hb : 0 < b) :
    ∑ y, g.ρ y * g.burden b y ≤ n^2*K := by
  have he (y) : g.burden b y = ∑ i ∈ g.T,
      bit (g.A i ⊆ g.s y) * bill g.T g.A g.r b (g.s y) i := by
    simp [burden,expenses,ready,sum_filter,bit]
  simp_rw [he,mul_sum]
  rw [sum_comm]
  refine (sum_le_sum (h.paid b hb)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left h.total (sq_nonneg _)

theorem in_kept (y) :
    y ∈ g.kept n u ↔ Keep g.T g.A (g.s y) n u (g.val y) := by
  classical simp [kept]

theorem has {y} (hp : 0 < g.val y) : ∃ c, g.P y c := by
  by_contra! hh
  simp [val,prob,hh,bit] at hp

theorem Valid.length (h : g.Valid a K α n) {y} (hp : 0 < g.val y) :
    α*n ≤ (g.rows y).card := by
  obtain ⟨c,hc⟩ := has hp
  exact (labels _ _ _ (h.contact y c hc)).2

theorem Valid.active (h : g.Valid a K α n) (hn : 1 < α*n) {y} (hp : 0 < g.val y) :
    (g.rows y).Nonempty :=
  card_pos.mp (by exact_mod_cast (zero_lt_one.trans (hn.trans_le (h.length hp)) :
    (0:ℝ) < (g.rows y).card))

theorem Valid.discard (h : g.Valid a K α n) (ha : 0 < a) (hK : 0 < K) (hα : 0 < α)
    (hn : 0 < n) (hn' : 1 < α*n) (hu : 0 < u) (hu' : u ≤ 1) (hN : 1 ≤ n*u)
    (y : Y) (hy : y ∉ g.kept n u) :
    g.val y * n^2 ≤ 128 * (max 1 (radius a K α)) * u^2 * g.burden (n^2) y := by
  have hp : 0 < n^2 := by positivity
  by_cases hv : 0 < g.val y
  · obtain ⟨c,hc⟩ := has hv
    refine small_cost g.T g.A g.r (g.s y) hn hu hu' (le_max_left _ _) hN h.speed h.size
      (h.active hn' hv) (floor_cost _ _ _ _ h.speed hp hn' (h.contact y c hc)) ?_
      (mt (in_kept _).mpr hy)
    refine (narrow g.μ g.F _ (g.P y) ha hK hα hn h.centers
      (fun i hi => (labels _ _ _ (h.contact y i hi)).1)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hnn : 0 ≤ g.burden (n^2) y := nonneg _ _ _ _ h.nn hp
  exact (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hv) hp.le).trans (by positivity)

end Frame
end Barrier.Plant
