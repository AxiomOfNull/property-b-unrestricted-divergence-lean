import Barrier.Convert


noncomputable section
namespace Barrier.Arena
open Finset ErdosAsymptotic.Exchange ErdosAsymptotic.Colour
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

open Rows
open scoped Classical
variable {D L : ℕ} [NeZero D] {A : Arena V I} {c : Bool} {b : I} {s j : ℕ}
    {P : I → Prop} {x : V → Fin D} {M : System V (Fin D) I}
    {a v : V}

open ErdosAsymptotic.Grid

variable {J : Type} {r b₀ : V → ℕ} {m : ℕ}
    {A₁ X : Type} [Fintype X] {B : A₁ → V → ℝ}
    {σ : Sign.Screen A₁ X (Sign.kernel B univ)} {z : X → V → Bool}

def occurs (M : System V (Fin D) I) (L : ℕ) (G : Finset J) (Z : J → Stage V I) (x : V → Fin D) :=
  ∃ i ∈ G, ∃ k ∈ (Z i).stops, (Z i).hit M L k x

def supply (M : System V (Fin D) I) (G : Finset J) (Z : J → Stage V I)
    (r : V → ℕ) (α n : ℝ) (row : I → Prop) (C : J → Prop) (x : V → Fin D) :=
  ∃ i ∈ G, (Z i).supplied M r α n row (C i) x

theorem union_two {Ω : Type} [Fintype Ω] {P : Ω → Prop} (Q T : Ω → Prop)
    (h : ∀ x, P x → Q x ∨ T x) : pr P ≤ pr Q + pr T := by
  unfold pr
  rw [← E_add]
  apply E_mono
  intro x
  by_cases hp : P x
  · rw [bit_pos hp]
    rcases h x hp with hh|hh
    · rw [bit_pos hh];exact le_add_of_nonneg_right (bit_nn _)
    rw [bit_pos hh];exact le_add_of_nonneg_left (bit_nn _)
  rw [bit_neg hp];exact add_nonneg (bit_nn _) (bit_nn _)

theorem gather {α n : ℝ} (ha : 0 < α) (hn : 0 < n) (r : V → ℕ)
    (G : Finset J) (Z : J → Stage V I) (row : I → Prop) (C : J → Prop)
    (hf : ∀ i ∈ G, (Z i).Covers M row (C i))
    (ht : Interior M b₀ r m L) (hs : Sign.Full B σ z) (P : X → Prop) :
    pr (occurs M L G Z) ≤
      (∑ i ∈ G, pr ((Z i).localLoss M r α n)) +
      (σ.μ.avg (fun a => bit (¬ P a)) +
        ∑ i ∈ G, testPr M b₀ r m L σ.μ z P ((Z i).badTest M L)) +
      pr (supply M G Z r α n row C) := by
  let Q x := ∃ i ∈ G, (Z i).localLoss M r α n x
  let T y := ∃ i ∈ G, (Z i).badTest M L y
  let U x := T (Sign.readout L M.time x)
  have he : pr U ≤ _ := screened_union M ht hs P G (fun i => (Z i).badTest M L) T
    (fun _ h => h)
  have hl : pr Q ≤ ∑ i ∈ G, pr ((Z i).localLoss M r α n) :=
    union_bound (I:=G) (Q:=fun i => (Z i).localLoss M r α n) fun _ h => h
  refine le_trans (union_two (fun x => Q x ∨ U x) (supply M G Z r α n row C) ?_)
    (add_le_add ((union_two Q U (fun _ h => h)).trans (add_le_add hl he)) le_rfl)
  rintro x ⟨i,hi,k,hk,hh⟩
  rcases (Z i).convert_hit M (r:=r) ha hn (hf i hi) hk hh with h|h|h
  · exact Or.inl (Or.inl ⟨i,hi,h⟩)
  · exact Or.inl (Or.inr ⟨i,hi,h⟩)
  exact Or.inr ⟨i,hi,h⟩

end Barrier.Arena
