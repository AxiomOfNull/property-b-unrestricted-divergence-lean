import Barrier.GridBudget
import EXPERIMENTS.Distance

noncomputable section
namespace Barrier.Plant
open Finset ErdosAsymptotic.Grid
variable {V R : Type*} [DecidableEq V] (T : Finset R) (A : R → Finset V)
    (r : V → ℝ) (P : Finset V)

def ready (S : Finset V) := T.filter (fun i => A i ⊆ S)
def dist (i : R) := ∑ v ∈ A i \ P, r v
def load (c : R → ℝ) (S : Finset V) := ∑ i ∈ ready T A S, c i
def curve (c : R → ℝ) (b : ℝ) (S : Finset V) := load T A c S / (b + load T A c S)

theorem curve_good {c : R → ℝ} {b : ℝ} (hc : ∀ i, 0 ≤ c i) (hb : 0 < b) :
    Monotone (curve T A c b) ∧ ∀ S, 0 ≤ curve T A c b S ∧ curve T A c b S ≤ 1 := by
  have nn (S) : 0 ≤ load T A c S := sum_nonneg fun _ _ => hc _
  constructor
  · intro S S' h
    have h₁ := nn S
    have h₂ := nn S'
    have h₃ : load T A c S ≤ load T A c S' :=
      sum_le_sum_of_subset_of_nonneg (fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,((mem_filter.mp hi).2).trans h⟩)
        (fun _ _ _ => hc _)
    unfold curve
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h₃ hb.le]
  · intro S
    have h₁ := nn S
    unfold curve
    exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

theorem erased (S : Finset V) (v : V) (h : P ⊆ S) :
    ready T A (S.erase v ∪ P) = (ready T A S).filter fun i => v ∉ A i \ P := by
  ext i
  simp only [ready,mem_filter,mem_sdiff,not_and]
  constructor
  · rintro ⟨hi,ha⟩
    refine ⟨⟨hi,ha.trans (union_subset (erase_subset _ _) h)⟩,?_⟩
    intro hv hp
    exact (mem_erase.mp ((mem_union.mp (ha hv)).resolve_right hp)).1 rfl
  · rintro ⟨⟨hi,ha⟩,hh⟩
    refine ⟨hi,?_⟩
    intro w hw
    by_cases he : w = v
    · subst w; exact mem_union_right _ (by by_contra hh'; exact hh hw hh')
    exact mem_union_left _ (mem_erase.mpr ⟨he,ha hw⟩)

variable [Fintype V]
theorem drop {c : R → ℝ} (hr : ∀ v, 0 ≤ r v) (hc : ∀ i, 0 ≤ c i)
    {b : ℝ} (hb : 0 < b) {S : Finset V} (h : P ⊆ S) :
    b / (b + load T A c S)^2 * (∑ i ∈ ready T A S, c i * dist A r P i) ≤
      loss r (pin P (curve T A c b)) S := by
  let U := ready T A S
  let z (v) := ∑ i ∈ U, if v ∈ A i \ P then c i else 0
  have hz (v) : 0 ≤ z v := sum_nonneg fun i _ => by split <;> [exact hc _;exact le_rfl]
  have splitcap (v) : load T A c (S.erase v ∪ P) = load T A c S - z v := by
    rw [load,erased T A P S v h,sum_filter]
    unfold z U load
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by by_cases hh : v ∈ A i \ P <;> simp [hh]
  have hsum : ∑ i ∈ ready T A S, c i * dist A r P i = ∑ v, r v * z v := by
    unfold z U
    simp_rw [mul_sum]
    rw [sum_comm (s:=univ)]
    refine sum_congr rfl fun i _ => ?_
    simp only [dist,mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
    rw [← sum_mul,mul_comm]
  rw [hsum,mul_sum]
  refine sum_le_sum fun v _ => ?_
  have hu : z v ≤ load T A c S := sum_le_sum fun i _ => by split <;> [exact le_rfl;exact hc _]
  simp only [pin,curve,union_eq_left.mpr h,splitcap]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (ContactEstimates.cap_drop _ _ _ hb (hz v) hu) (hr v)

end Barrier.Plant
