import Barrier.Pack

noncomputable section
namespace Barrier.ShortCut
open Finset ErdosAsymptotic.Grid Real Plant
open scoped Classical
variable {V I C : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Rows Factory Restrict
variable (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R l : ℕ} [NeZero (size n k)] {a A η X B g : ℝ}


variable (h : Fits n k U T R) (hA : 0 < A) (hs : Pruned q S A n η X B g)
    (hc : ∀ b, ∀ i ∈ rows b, S.live b i) (hg : 0 ≤ g) (hsmall : 2*((U:ℝ)+T)*g ≤ 1)
    (hf : ∀ b, ∀ i ∈ rows b, |velocity (speed S.fresh R) (S.edge i)-n| ≤ g*n)
    (hgrid : 2*(∑ v, speed S.fresh R v) ≤ k)
    (ha : 0 < a) (hl : 0 < l)
include h hA hs hc hg hsmall hf ha
include hgrid

theorem pack_grid (ht : 2 ≤ a*n) (l : ℕ) :
    (∑ t ∈ range (span k U T), vol n k l * (a/3 * pr (pack S rows c n k U T R l t a))) ≤
      factor a B * scaleCost A l := by
  let M := run n k U R S (rows c) (span k U T) 0
  let F := rows (!c)
  let w := fun i : ↥F => (S.side q.z (!c)).w i
  let r := fun v => (speed S.fresh R v:ℝ)
  let L := span k U T
  let P := pressure (rows c) S.edge w (projected S F) a n
  have hn : 0 < (n:ℝ) := by exact_mod_cast h.pos
  have hb : 0 ≤ B := by
    rw [← div_mul_cancel₀ B (sq_pos_of_pos hn).ne',← hs.scale.pair]
    exact mul_nonneg q.dpos.le (sq_nonneg _)
  have hpay := tariff_paid S q rows c h hA hs (hc c) hg hsmall (hf c) hgrid l
  have hd (y : Fin L × (V → Fin (size n k))) : 0 ≤ Plant.density (tariff A n k U l) y := by
    unfold Plant.density tariff vol amp;positivity
  have hr v : 1 ≤ r v := by unfold r;exact_mod_cast (speed_pos S.fresh h.nonzero v)
  have hz (i : I) (_ : i ∈ rows c) : ((S.edge i).card:ℝ) ≤ n :=
    hs.scale.size ▸ hs.reduced.sound.size i
  have hp := pressure_paid (rows c) S.edge r w (projected S F) _ _ _ hd hpay
    hn ha ht hb hr hz (fun i => (S.side q.z (!c)).nn _) (part_le S q (!c) F hs)
    (hit_two S q (!c) F hs)
  have htot : ∑ i ∈ rows c, tariffRow S q c A l i ≤ scaleCost A l := by
    unfold tariffRow
    rw [← mul_sum]
    exact mul_le_of_le_one_right (by unfold scaleCost;positivity)
      ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ =>
        (S.side q.z c).nn i)).trans (hs.reduced.total_lt c).le)
  refine le_trans (sum_le_sum fun t ht' => pack_cost S q rows c h hA hs hc hg hsmall hf ha
    (mem_range.mp ht') l) ?_
  exact (gridSum M.time (tariff A n k U l) L P).symm.le.trans
    (hp.trans (mul_le_mul_of_nonneg_left htot (factor_nn _ _)))

end Barrier.ShortCut
