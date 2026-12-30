import Barrier.Union
import Barrier.FinalGap

noncomputable section
namespace Barrier.Product
open Finset Real ErdosAsymptotic.Grid
variable {V Y R : Type} [Fintype V] [DecidableEq V] [Fintype R] [Fintype Y]
    (π₀ : Law Y) (ν : Y → Law R) (E : Y → R → Finset V)

abbrev Pos (k : ℕ) := Option (Fin k)
abbrev Batch (Y R : Type) (k : ℕ) := Y × (Pos k → R)
def sample (k : ℕ) := π₀.joint (fun y => (ν y).iid (Pos k))
def anchor (z : Y × R) := E z.1 z.2
def picked {k : ℕ} (z : Batch Y R k) (i : Pos k) := E z.1 (z.2 i)

omit [Fintype V] [DecidableEq V] in
theorem one_anchor {k : ℕ} (i : Pos k) (f : Finset V → ℝ) :
    (sample π₀ ν k).avg (fun z => f (picked E z i)) =
      (π₀.joint ν).avg (fun z => f (anchor E z)) := by
  rw [sample,Law.joint_avg,Law.joint_avg]
  exact congrArg π₀.avg (funext fun y => Law.iid_one (ν y) i (fun r => f (E y r)))

omit [Fintype V] in
theorem test_bound {a K : ℝ} (ha : 0 < a) (k : ℕ)
    (h : Series.SelfBound (π₀.joint ν) (anchor E) a K) :
    Series.SelfBound (sample π₀ ν k) (unionRows (picked E)) (a/((k:ℝ)+1)^2) K := by
  rw [← show (Fintype.card (Pos k):ℝ) = k+1 by simp [Pos]]
  refine union_exp _ _ ha fun i j => ?_
  rw [Law.pair_avg]
  have e (z : Batch Y R k) := one_anchor π₀ ν E j
    (fun T => exp (a*((picked E z i ∩ T).card:ℝ)))
  simp_rw [e]
  rw [one_anchor π₀ ν E i (fun S => (π₀.joint ν).avg (fun z => exp (a*((S ∩ anchor E z).card:ℝ))))]
  unfold Series.SelfBound at h
  rw [Law.pair_avg] at h
  exact h

def check (d : ℝ) (s : Finset V) (y : Y) {k : ℕ} (i : Pos k) (r : R) :=
  match i with
  | none => unique (ν y) (E y) d s r
  | some _ => 1 - missed (E y) s r

def event (k : ℕ) (d : ℝ) (z : Batch Y R k) (s : Finset V) :=
  ∏ i, check ν E d s z.1 i (z.2 i)

omit [Fintype V] [Fintype Y] in
theorem unique_bound (y : Y) (r : R) (d : ℝ) (s : Finset V) :
    0 ≤ unique (ν y) (E y) d s r ∧ unique (ν y) (E y) d s r ≤ 1 := by
  refine ⟨sum_nonneg fun _ _ => bit_nn _,?_⟩
  unfold unique
  by_cases h : ∃ v ∈ light (ν y) (E y) d r, s ∩ E y r = {v}
  · obtain ⟨v,hv,he⟩ := h
    rw [sum_eq_single_of_mem v hv,bit_pos he]
    intro w _ hw
    exact bit_neg fun hh => hw (singleton_inj.mp (hh.symm.trans he))
  · rw [sum_eq_zero (fun v hv => bit_neg (fun hh => h ⟨v,hv,hh⟩))]
    exact zero_le_one

omit [Fintype V] [Fintype Y] in
theorem event_bound (k : ℕ) (d : ℝ) : Series.bounded (event ν E k d) 1 := by
  intro z s
  rw [event,Finset.abs_prod]
  refine (prod_le_prod₀ (g := fun _ => (1:ℝ)) (fun _ _ => abs_nonneg _) ?_).trans_eq (by simp)
  rintro (_ | i) _
  · exact (abs_of_nonneg (unique_bound ν E _ _ _ _).1).trans_le (unique_bound ν E _ _ _ _).2
  · simp only [check,missed,bit]
    split <;> norm_num

omit [Fintype V] [Fintype Y] in
theorem visible (k : ℕ) (d : ℝ) (z : Batch Y R k) (s : Finset V) :
    event ν E k d z (s ∩ unionRows (picked E) z) = event ν E k d z s := by
  have h (i : Pos k) : s ∩ unionRows (picked E) z ∩ E z.1 (z.2 i) = s ∩ E z.1 (z.2 i) := by
    rw [inter_assoc]; exact congrArg (s ∩ ·) (inter_eq_right.mpr (sub_union (picked E) z i))
  refine prod_congr rfl ?_
  rintro (_ | i) _
  · simp only [check,unique,h none]
  · simp only [check,missed,disjoint_iff_inter_eq_empty,h (some i)]

variable (k : ℕ) (d : ℝ)

omit [Fintype V] in
theorem sampled (s : Finset V) :
    (sample π₀ ν k).avg (fun z => event ν E k d z s) =
      π₀.avg (fun y => statistic (ν y) (E y) d k s) := by
  rw [sample,Law.joint_avg]
  congr 1
  funext y
  unfold event
  rw [Law.iid_prod _ (check ν E d s y),Fintype.prod_option]
  unfold check
  simp only [Law.sub,Law.const,prod_const,card_univ,Fintype.card_fin]
  rfl

theorem evaluate (τ : Law (Finset V)) :
    (sample π₀ ν k).avg (fun z => τ.avg (fun s =>
      event ν E k d z (s ∩ unionRows (picked E) z))) =
    testValue π₀ ν E d k τ := by
  simp_rw [visible]
  rw [Law.commute]
  simp_rw [sampled]
  rw [Law.commute]
  rfl

end Barrier.Product
