import Barrier.Batch
noncomputable section
namespace Barrier.Array
open Finset ErdosAsymptotic.Grid Series

variable {V X Y : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]

/-- The size condition holds on the indexed centers before pushforward.
There is no size condition on null atoms of the powerset. -/
def Sampled (σ : Law (Finset V)) (n a K A B : ℝ) :=
  ∃ (X : Type) (_ : Fintype X) (μ : Law X) (F : X → Finset V),
    σ = μ.image F ∧ Admissible μ F n a K A B

theorem imgSelf (μ : Law X) (F : X → Finset V) {a K : ℝ}
    (h : SelfBound μ F a K) : SelfBound (μ.image F) id a K := by
  simp only [SelfBound,Law.pair_avg,Law.image_avg]
  rw [SelfBound,Law.pair_avg] at h
  exact h

theorem imgError (μ : Law X) (F : X → Finset V) (τ : Law (Finset V)) (s : ℕ) :
    error (μ.image F) id τ s = error μ F τ s := by
  simp only [error,inclusion,Law.image_avg]
  rfl

variable {σ : Law (Finset V)} {a K n A B : ℝ}
theorem Sampled.self (h : Sampled σ n a K A B) : SelfBound σ id a K := by
  obtain ⟨X,_,μ,F,rfl,hh⟩ := h
  exact imgSelf _ _ hh.2.1

theorem Sampled.clip (h : Sampled σ n a K A B)
    (P : Finset V → Prop) (f : Finset V → ℝ) :
    σ.avg (fun s => bit (P s ∧ (s.card:ℝ) ≤ n) * f s) =
    σ.avg (fun s => bit (P s) * f s) := by
  obtain ⟨X,_,μ,F,rfl,hh⟩ := h
  rw [Law.image_avg,Law.image_avg]
  exact congrArg μ.avg (funext fun i => by simp [hh.1 i])

end Barrier.Array
