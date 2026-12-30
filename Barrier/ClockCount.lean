import Barrier.ThinClock
import Barrier.SpeedCut
noncomputable section
namespace Barrier.Triples
open Finset ErdosAsymptotic.Grid Plant
open scoped Classical
variable {V I Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]

variable {U : Type} [Fintype U] [Nonempty U]
namespace Plan
variable (p : Plan V I U) (d c w : ℕ) (S : Finset V)

def qualified (T : Finset I) (m : ℝ) : Prop :=
  (∀ i ∈ T, m + p.n/p.D ≤ ∑ v ∈ p.A i, p.r v) ∧
  ∀ Z ⊆ S, m ≤ ∑ v ∈ Z, p.r v → p.cheap c w S Z

theorem inputs (h : p.Valid) (ho : d ≤ c) (hu : p.highBound d w S)
    (T : Finset I) {m : ℝ} (hq : p.qualified c w S T m) :
    (p.trial d c w S).Inputs (ready T p.A S) := by
  let t := p.trial d c w S
  let J := ready T p.A S
  have ht := p.bounds d c w S h ho
  have hd := zero_lt_one.trans_le h.loss
  have hn := h.base
  have ha : ∀ i ∈ J, m + t.n/t.D ≤ ∑ v ∈ t.A i, t.r v :=
    fun i hi => hq.1 _ (mem_filter.mp hi).1
  refine ⟨ht,p.upper d c w S hu,?_,?_⟩
  · intro i hi
    exact p.thin d c w S h hu _ (hq.2 _ (mem_filter.mp hi).2
      ((le_add_of_nonneg_right (div_nonneg hn.le hd.le)).trans (ha i hi)))
  by_cases hp : 0 < t.q J
  case neg =>
    right
    exact (mul_nonpos_of_nonneg_of_nonpos hn.le (le_of_not_gt hp)).trans
      (mul_nonneg hd.le (t.rare_nn ht J))
  rcases le_total m (∑ v ∈ t.common J, t.r v) with hh|hh
  · exact Or.inl (p.thin d c w S h hu _ (hq.2 _ (t.common_sub T S hp) hh))
  exact Or.inr (t.short_common ht ha hh)

def bill (T : Finset I) := (p.trial 0 0 0 ∅).total T

theorem count (h : p.Valid) (ho : d ≤ c) (hu : p.highBound d w S)
    (T : Finset I) {m : ℝ} (hq : p.qualified c w S T m) :
    wt (mass p.law (p.R w S)) ((p.trial d c w S).win (ready T p.A S))*p.n^2 ≤
      144*p.H*pr (box (p.R w S))*p.D^2*p.bill T S :=
  (p.trial d c w S).master_count T S (p.inputs d c w S h ho hu T hq)

end Plan
end Barrier.Triples
