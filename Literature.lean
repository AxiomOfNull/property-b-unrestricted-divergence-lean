import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Analysis.Real.Sqrt

/- The specifications have no project imports. -/
namespace Literature
open Filter

def Split {V : Type} (H : Finset (Finset V)) : Prop :=
  ∃ S : Set V, ∀ E ∈ H, (∃ v ∈ E, v ∈ S) ∧ (∃ w ∈ E, w ∉ S)

def Bicolour {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ S : Set V, ∀ u v, G.Adj u v → (u ∈ S ↔ v ∉ S)

def Select {V A : Type} (G : SimpleGraph V) (L : V → Finset A) : Prop :=
  ∃ f : ∀ v, ↥(L v), ∀ u v, G.Adj u v → (f u).val ≠ (f v).val

def edgeCounts (n : ℕ) : Set ℕ :=
  {m | ∃ (V : Type) (_ : Fintype V) (H : Finset (Finset V)),
    (∀ E ∈ H, E.card = n) ∧ ¬ Split H ∧ H.card = m}

def orders (n : ℕ) : Set ℕ :=
  {d | ∃ (V A : Type) (_ : Fintype V) (G : SimpleGraph V) (L : V → Finset A),
    Bicolour G ∧ (∀ v, (L v).card = n) ∧ ¬ Select G L ∧ Fintype.card V = d}

noncomputable def minimumEdges (n : ℕ) := sInf (edgeCounts n)
noncomputable def minimumOrder (n : ℕ) := sInf (orders n)

def Strong : Prop :=
  ∀ a : ℝ, 0 < a → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    (∀ (V : Type) [Fintype V] (H : Finset (Finset V)),
      (∀ E ∈ H, E.card = n) → (H.card : ℝ) ≤ a * 2^n * Real.sqrt n → Split H) ∧
    (∀ (V A : Type) [Fintype V] (G : SimpleGraph V) (L : V → Finset A),
      Bicolour G → (∀ v, (L v).card = n) →
      (Fintype.card V : ℝ) ≤ a * 2^n * Real.sqrt n → Select G L)

def EventuallyStrict : Prop :=
  ∀ a : ℝ, 0 < a → ∀ᶠ n : ℕ in atTop,
    a * 2^n * Real.sqrt n < minimumEdges n ∧
    a * 2^n * Real.sqrt n < minimumOrder n

def Limits : Prop :=
  Tendsto (fun n : ℕ => (minimumEdges n : ℝ) / ((2:ℝ)^n * Real.sqrt n)) atTop atTop ∧
  Tendsto (fun n : ℕ => (minimumOrder n : ℝ) / ((2:ℝ)^n * Real.sqrt n)) atTop atTop
end Literature
