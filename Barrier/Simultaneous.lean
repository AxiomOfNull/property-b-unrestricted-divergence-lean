import Barrier.Window

/-! Integrated estimate without conditional probabilities in its hypotheses.
The weight of a center is unnormalized here. Thus the square root factor
in the paper has cancelled. -/
noncomputable section
namespace Barrier.Rows
open Finset ErdosAsymptotic.Grid

variable {V R C T I : Type*} [Fintype V] [DecidableEq V] {D : ℕ} [NeZero D]
    [Fintype C] [DecidableEq C] [Fintype T] [DecidableEq T] [Fintype I]
    {M : System V (Fin D) R} {b r : V → ℕ} {lo hi : ℕ}

def rowBudget (M : System V (Fin D) R) :=
  ∑ e ∈ M.rows, (1/2:ℝ)^(M.edge e).card * Real.exp (∑ v ∈ M.edge e, delta M M.last v)

theorem simultaneous (h : Window M b r lo hi) (F : C → Finset V) (B : T → ℝ) (atTime : T → ℕ)
    (f : I → C) (s u : I → ℕ) (dest : I → T) (J : ℕ) (level : I → Fin J)
    (P : (V → Fin D) → Prop) {a n : ℝ} (hn : 0 < n) (ha : 0 < a)
    (hsize : ∀ c, ((F c).card : ℝ) ≤ n)
    (hspeed : ∀ c, ∑ v ∈ F c, (r v:ℝ) ≤ 2*n)
    (hstart : ∀ i, lo ≤ s i ∧ s i ≤ hi)
    (hstep : ∀ i, u i ≤ atTime (dest i))
    (hend : ∀ t, lo ≤ atTime t ∧ atTime t ≤ hi ∧ atTime t ≤ M.last)
    (htilt : ∀ i, -(∑ v ∈ F (f i), delta M (s i) v) ≤ B (dest i))
    (index : Function.Injective (fun i => (f i,dest i,level i)))
    (cover : ∀ x, P x → ∃ i, minAt M (F (f i)) (s i+1) x ∧
        (∑ v ∈ F (f i) \ M.fresh, (r v:ℝ)) ≤ 4*a*n ∧
        8*a*n ≤ ∑ v ∈ F (f i), (r v:ℝ) * fee M (F (f i)) (u i) (atTime (dest i)) x v) :
    a^2/24 * (pr P - 2 * (rowBudget M / (M.limit+1:ℝ)) / a) ≤
      ∑ t, (J:ℝ) * (6*n/D*Real.exp (B t)) *
        E (value M a n F (fun c => (1/2:ℝ)^(F c).card) (atTime t)) := by
  have hb : pr (bad M) ≤ rowBudget M / (M.limit+1:ℝ) :=
    (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact bad_cost M)
  refine le_trans ?_ (grid13 M F (fun c => (1/2:ℝ)^(F c).card)
    (fun t => 6*n/D*Real.exp (B t)) atTime f (fun i => s i+1) u dest J P hn ha
    (fun _ => by positivity) (fun _ => by positivity) hsize hstep
    (fun t => (hend t).2.2) ?_ ?_ ?_ ?_)
  · gcongr
  · intro i v _
    unfold arrived
    rw [one_pr v (fun u => M.time v u ≤ atTime (dest i))]
    exact (h.margin (hend _).1 (hend _).2.1 v).1
  · intro i
    exact h.minimum _ (hstart i).1 (hstart i).2 (hspeed _) (htilt i)
  · intro c t
    rw [← Fintype.card_fin J]
    rw [← card_univ]
    refine card_le_card_of_injOn level (fun i _ => mem_univ _) ?_
    intro i hi j hj he
    have h₁ := (mem_filter.mp hi).2
    have h₂ := (mem_filter.mp hj).2
    apply index
    simp [h₁,h₂,he]
  · intro x hx
    obtain ⟨i,h₀,h₁,h₂⟩ := cover x hx
    refine ⟨i,h₀,rich_of_fee M _ _ _ _ _ _ (fun v => (r v:ℝ))
      (fun _ _ => by positivity) (fun v hv => ?_) h₁ h₂⟩
    simp [h.fresh v hv]

end Barrier.Rows
