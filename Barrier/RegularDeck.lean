import Barrier.GridMarginals

noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Real Restrict
variable (S : Board V I) (q : Rates) (c : Bool) (E F : Finset I)
    {n k U T R : ℕ} [NeZero (size n k)] {A η X B g : ℝ}

variable {K m : ℝ} {l : ℕ}

open Plant Series
def indexed (n k U R L limit : ℕ) := run n k U R (deck S E) univ L limit
def center (i : ↥F) := S.edge i

theorem regular (h : Fits n k U T R) (hA : 0 < A) (hs : Pruned q S A n η X B g)
    (hc : ∀ i ∈ E, S.live c i) (hg : 0 ≤ g) (hsmall : 2*((U:ℝ)+T)*g ≤ 1)
    (hf : ∀ i ∈ E, |velocity (speed S.fresh R) (S.edge i)-n| ≤ g*n)
    (hm : 0 < m) (hl : m ≤ part S q (!c) F)
    (hk : scaleCost A l*160 ≤ K*m) (hk' : scaleCost A l ≤ K)
    {H a α : ℝ} (ha : 0 < α) (hv : 2*g*n ≤ n/H)
    (hgrid : 2*(∑ v, speed S.fresh R v) ≤ k)
    (he : Plant.Frame.Chosen.energy univ (prior S q c E l A) (projected S E) a ≤ K)
    (he' : SelfBound (law S q (!c) F (hm.trans_le hl)) (projected S F) a K) :
    RegularGrid (indexed S E n k U R (span k U T) (allowance n η α))
      (fun v => base n k U (speed S.fresh R v)) (speed S.fresh R)
      (center S F) (law S q (!c) F (hm.trans_le hl)) (prior S q c E l A)
      (timeMass S q (!c) F l A n k U) (span k U T) a K α n η X H (X/m) (B/m) := by
  have ht : 0 < η := q.positive.trans_le hs.scale.upper
  have hn : 0 ≤ scaleCost A l := by unfold scaleCost;positivity
  have hh : 0 < part S q (!c) F := hm.trans_le hl
  have hp := marginals S q (!c) F hs hm hl
  have hsize (i : I) : ((S.edge i).card:ℝ) ≤ n := hs.scale.size ▸ hs.reduced.sound.size i
  refine ⟨window (deck S E) univ _ _ h,?_,le_rfl,?_,?_,?_,fun i => hsize i,?_,?_,
    he,he',fun i => hsize i,?_,hp.1,hp.2,?_,Nat.floor_le (by positivity)⟩
  · refine le_trans ?_ (mesh_fine S h hgrid)
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · intro t _
    unfold timeMass;positivity
  · intro i _
    exact mul_nonneg hn ((S.side q.z c).nn _)
  · change ∑ i : ↥E, scaleCost A l * (S.side q.z c).w i ≤ K
    rw [← mul_sum]
    exact (mul_le_of_le_one_right hn (part_le S q c E hs)).trans hk'
  · intro i j
    change velocity (speed S.fresh R) (S.edge i) ≤ velocity (speed S.fresh R) (S.edge j) + n/H
    linarith only [hv,(abs_le.mp (hf i i.property)).2,(abs_le.mp (hf j j.property)).1]
  · intro i _ t ht'
    exact pays S q c E F l h hA hs hc hg hsmall hf _ i ht'
  · intro v
    change ∑ i : ↥E, scaleCost A l * (S.side q.z c).w i * bit (v ∈ projected S E i) ≤ K * X/n
    simp only [mul_assoc,← mul_sum]
    rw [mul_div_assoc]
    exact mul_le_mul hk' (hit_point S q c E hs v)
      (sum_nonneg fun i _ => mul_nonneg ((S.side q.z c).nn _) (bit_nn _)) (hn.trans hk')
  have eq (i : ↥E) (j : ↥F) : overlap
      (indexed S E n k U R (span k U T) (allowance n η α)) (center S F) j i ↔ S.mark i j := by
    simp only [overlap,indexed,run,deck,center,Board.mark,mem_inter]
    exact exists_congr fun v => by tauto
  simp only [eq]
  exact sharing S q c E F hs hm hl hk

end Barrier.Factory
