import Barrier.Frame

noncomputable section
namespace Barrier.Plant
open Finset ErdosAsymptotic.Grid Series Real

theorem attach_sum {Y : Type} (s : Finset Y) (f : Y → ℝ) :
    ∑ y : ↥s, f y.val = ∑ y ∈ s, f y := sum_attach s f

def divide {Y : Type} (s : Finset Y) (ρ : Y → ℝ) (hn : ∀ y, 0 ≤ ρ y)
    (hp : 0 < ∑ y ∈ s, ρ y) : Law ↥s where
  p y := ρ y.val / (∑ y ∈ s, ρ y)
  nn y := div_nonneg (hn _) hp.le
  unit := by
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul,attach_sum, mul_inv_cancel₀ hp.ne']

variable {V R Y C : Type} [Fintype V] [DecidableEq V] [Fintype Y] [Fintype C]
  {g : Frame V R Y C} {a K α n u b δ : ℝ}

def errorFactor (a K α u : ℝ) := 128 * max 1 (radius a K α) * u^2 * K

namespace Frame
def mass (g : Frame V R Y C) (n u : ℝ) := ∑ y ∈ g.kept n u, g.ρ y

theorem Valid.lower_mass (h : g.Valid a K α n) (ha : 0 < a) (hK : 0 < K) (hα : 0 < α)
    (hn : 0 < n) (hn' : 1 < α*n) (hu : 0 < u) (hu' : u ≤ 1) (hN : 1 ≤ n*u)
    (he : errorFactor a K α u ≤ δ) (h13 : 2*δ ≤ ∑ y, g.ρ y * g.val y) :
    δ ≤ g.mass n u := by
  classical
  let B := 128 * max 1 (radius a K α) * u^2
  have hb : 0 ≤ B := by unfold B; positivity
  have heq (y) : g.ρ y*g.val y*n^2 ≤
      (if y ∈ g.kept n u then g.ρ y else 0)*n^2 + B*(g.ρ y*g.burden (n^2) y) := by
    have hm := h.mass y
    by_cases hy : y ∈ g.kept n u
    · have hv : g.val y ≤ 1 :=
        (g.μ.mono (g:=fun _ => 1) (fun c => by unfold bit; split <;> norm_num)).trans_eq (g.μ.const _)
      have hc : 0 ≤ g.burden (n^2) y := nonneg _ _ _ _ h.nn (by positivity)
      rw [ite_eq_left hy]
      exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hm hv) (sq_nonneg _)).trans
        (le_add_of_nonneg_right (by positivity))
    rw [ite_eq_right hy,zero_mul,zero_add,mul_assoc,mul_left_comm B]
    exact mul_le_mul_of_nonneg_left (h.discard ha hK hα hn hn' hu hu' hN y hy) hm
  have hh := sum_le_sum (s:=univ) fun y _ => heq y
  rw [sum_add_distrib,← sum_mul,← sum_mul,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter] at hh
  have hc := mul_le_mul_of_nonneg_left (h.cost (by positivity : 0 < n^2)) hb
  change B*K ≤ δ at he
  apply le_of_mul_le_mul_right _ (by positivity : 0 < n^2)
  unfold Frame.mass
  linarith only [hh,hc,mul_le_mul_of_nonneg_right h13 (sq_nonneg n),
    mul_le_mul_of_nonneg_right he (sq_nonneg n)]

variable (h : g.Valid a K α n) (hm : 0 < g.mass n u)
def Valid.law (h : g.Valid a K α n) (hm : 0 < g.mass n u) : Law ↥(g.kept n u) :=
  divide _ g.ρ h.mass hm

theorem Valid.reweight (f : ↥(g.kept n u) → ℝ) (l : Y → ℝ)
    (hl : ∀ y, 0 ≤ l y) (hf : ∀ y : ↥(g.kept n u), f y ≤ l y.val) :
    g.mass n u * (h.law hm).avg f ≤ ∑ y, g.ρ y * l y := by
  refine le_trans (mul_le_mul_of_nonneg_left ((h.law hm).mono hf) hm.le) ?_
  rw [Law.avg,mul_sum]
  refine le_trans (b:=∑ y ∈ g.kept n u, g.ρ y*l y) ?_
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => mul_nonneg (h.mass y) (hl y)))
  rw [← attach_sum _ (fun y => g.ρ y*l y)]
  refine sum_le_sum fun y _ => ?_
  change g.mass n u * ((g.ρ y.val / g.mass n u) * l y.val) ≤ _
  rw [← mul_assoc,mul_div_cancel₀ _ hm.ne']

end Frame
end Barrier.Plant
