module
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-! Exact obstruction formulations. No existential lower bound is asserted here. -/
namespace ErdosAsymptotic

def Uniform {α : Type*} (k : ℕ) (H : Finset (Finset α)) : Prop :=
  ∀ e ∈ H, e.card = k

/-- Both parts must occur on every edge, including in the empty-edge convention. -/
def PropertyB {α : Type*} (H : Finset (Finset α)) : Prop :=
  ∃ b : α → Fin 2, ∀ e ∈ H, ∀ j : Fin 2, ∃ x ∈ e, b x = j

def ListColorable {V α : Type*} (G : SimpleGraph V) (L : V → Finset α) : Prop :=
  ∃ f : G.Coloring α, ∀ v, f v ∈ L v

noncomputable def scale (k : ℕ) : ℝ := (2 : ℝ)^k * Real.sqrt k

/-- A lower bound for every obstruction, equivalently for the minimum number of edges. -/
def Bound901 (c : ℝ) (k : ℕ) : Prop :=
  ∀ {α : Type} (H : Finset (Finset α)), Uniform k H → ¬ PropertyB H →
    c * scale k ≤ (H.card : ℝ)

/-- Total vertex count, arbitrary bipartite simple graph and arbitrary list palette. -/
def Bound629 (c : ℝ) (k : ℕ) : Prop :=
  ∀ {V α : Type} [Fintype V] (G : SimpleGraph V) (L : V → Finset α),
    G.IsBipartite → (∀ v, (L v).card = k) → ¬ ListColorable G L →
    c * scale k ≤ (Fintype.card V : ℝ)

def Target901 : Prop := ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, Bound901 c k
def Target629 : Prop := ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, Bound629 c k

def Flagship : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, Bound901 c k ∧ Bound629 c k

theorem listColorable_of_propertyB {V α : Type*} [Fintype V] [DecidableEq α]
    {G : SimpleGraph V} (hG : G.IsBipartite) (L : V → Finset α)
    (hb : PropertyB (Finset.univ.image L)) : ListColorable G L := by
  obtain ⟨s, hs⟩ := hG
  obtain ⟨b, h⟩ := hb
  have h' (v : V) := h (L v) (Finset.mem_image_of_mem L (Finset.mem_univ v)) (s v)
  choose f hf hcol using h'
  refine ⟨SimpleGraph.Coloring.mk f ?_, hf⟩
  intro x y hxy heq
  apply hs hxy
  exact (hcol x).symm.trans ((congrArg b heq).trans (hcol y))

theorem bound629_of_bound901 {c : ℝ} {k : ℕ} (h : Bound901 c k) : Bound629 c k := by
  classical
  intro V α inst G L hb hsize hbad
  have hu : Uniform k (Finset.univ.image L) := by
    intro e he
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
    exact hsize v
  have hn : ¬ PropertyB (Finset.univ.image L) :=
    fun hp => hbad (listColorable_of_propertyB hb L hp)
  have hi : (Finset.univ.image L).card ≤ Fintype.card V :=
    Finset.card_image_le.trans_eq Finset.card_univ
  exact (h _ hu hn).trans (Nat.cast_le.mpr hi)

theorem flagship_iff_target901 : Flagship ↔ Target901 := by
  constructor
  · rintro ⟨c,hc,n,hn⟩
    exact ⟨c,hc,n,fun k hk => (hn k hk).1⟩
  · rintro ⟨c,hc,n,hn⟩
    exact ⟨c,hc,n,fun k hk => ⟨hn k hk, bound629_of_bound901 (hn k hk)⟩⟩

theorem target629_of_target901 (h : Target901) : Target629 := by
  obtain ⟨c,hc,n,hn⟩ := flagship_iff_target901.mpr h
  exact ⟨c,hc,n,fun k hk => (hn k hk).2⟩

end ErdosAsymptotic
