import Main
import Barrier.Numbered

/-! Independent statements in terms of Bool, explicit edge sizes and
arbitrary functions. The baseline uses one multiplier. The final declarations
quantify over every positive multiplier and give a common threshold. -/
namespace Independent
open Barrier ErdosAsymptotic

def Hypergraphs : Prop :=
  ∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (V : Type) (H : Finset (Finset V)),
      (∀ e ∈ H, e.card = n) →
      (H.card : ℝ) ≤ C * 2^n * Real.sqrt (n : ℝ) →
      ∃ b : V → Bool, ∀ e ∈ H,
        (∃ x ∈ e, b x = true) ∧ (∃ y ∈ e, b y = false)

def Lists : Prop :=
  ∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (V A : Type) [Fintype V] (G : SimpleGraph V) (L : V → Finset A),
      (∃ b : V → Bool, ∀ x y, G.Adj x y → b x ≠ b y) →
      (∀ x, (L x).card = n) →
      (Fintype.card V : ℝ) ≤ C * 2^n * Real.sqrt (n : ℝ) →
      ∃ f : V → A, (∀ x, f x ∈ L x) ∧ ∀ x y, G.Adj x y → f x ≠ f y

theorem hypergraphs_exact : Goal901 ↔ Hypergraphs := by
  constructor
  · intro h C hc
    obtain ⟨N,hN⟩ := h C hc
    refine ⟨N,?_⟩
    intro n hn V H hu hs
    obtain ⟨b,hb⟩ := hN n hn H hu (by simpa [scale,mul_assoc] using hs)
    refine ⟨fun v => decide (b v = 0),fun e he => ?_⟩
    obtain ⟨x,hx,h₁⟩ := hb e he 0
    obtain ⟨y,hy,h₂⟩ := hb e he 1
    exact ⟨⟨x,hx,by simp [h₁]⟩,y,hy,by simp [h₂]⟩
  intro h C hc
  obtain ⟨N,hN⟩ := h C hc
  refine ⟨N,?_⟩
  intro n hn V H hu hs
  obtain ⟨b,hb⟩ := hN n hn V H hu (by simpa [scale,mul_assoc] using hs)
  refine ⟨fun v => if b v then 0 else 1,fun e he j => ?_⟩
  obtain ⟨⟨x,hx,h₁⟩,y,hy,h₂⟩ := hb e he
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · exact ⟨x,hx,by simp [h₁]⟩
  · exact ⟨y,hy,by simp [h₂]⟩

theorem lists_exact : Goal629 ↔ Lists := by
  constructor
  · intro h C hc
    obtain ⟨N,hN⟩ := h C hc
    refine ⟨N,?_⟩
    intro n hn V A inst G L hg hu hs
    have hg' : G.IsBipartite := by
      obtain ⟨b,hb⟩ := hg
      refine ⟨fun v => if b v then 0 else 1,?_⟩
      intro x y hxy
      have hne := hb x y hxy
      cases hx : b x <;> cases hy : b y <;> simp_all
    obtain ⟨f,hf⟩ := hN n hn G L hg' hu (by simpa [scale,mul_assoc] using hs)
    exact ⟨fun v => f v,hf,fun x y hxy => f.valid hxy⟩
  intro h C hc
  obtain ⟨N,hN⟩ := h C hc
  refine ⟨N,?_⟩
  intro n hn V A inst G L hg hu hs
  obtain ⟨b,hb⟩ := hg
  have hg' : ∃ s : V → Bool, ∀ x y, G.Adj x y → s x ≠ s y := by
    refine ⟨fun v => decide (b v = 0),fun x y hxy => ?_⟩
    have hne : b x ≠ b y := hb hxy
    simp only [ne_eq,decide_eq_decide]
    omega
  obtain ⟨f,hf,hvalid⟩ := hN n hn V A G L hg' hu (by simpa [scale,mul_assoc] using hs)
  exact ⟨SimpleGraph.Coloring.mk f (fun {x y} hxy => hvalid x y hxy),hf⟩

theorem meaning :
    (Hypergraphs ↔ Diverges m) ∧ (Lists ↔ Diverges Nlist) ∧ (Hypergraphs ↔ Lists) :=
  ⟨hypergraphs_exact.symm.trans semantic901,lists_exact.symm.trans semantic629,
    hypergraphs_exact.symm.trans (goals_equivalent.trans lists_exact)⟩

end Independent

theorem independent_fixed_coefficient :
    exists c : Real, 0 < c /\
    exists k0 : Nat, forall k : Nat, k0 <= k ->
      (forall (A : Type) (H : Finset (Finset A)),
        (forall e, e ∈ H -> e.card = k) ->
        (Not (exists b : A -> Bool,
          forall e, e ∈ H ->
            (exists x, x ∈ e /\ b x = true) /\
            (exists y, y ∈ e /\ b y = false))) ->
        c * (2 : Real)^k * Real.sqrt (k : Real)
          <= (H.card : Real)) /\
      (forall (V A : Type) [Fintype V]
        (G : SimpleGraph V) (L : V -> Finset A),
        (exists s : V -> Bool,
          forall u v, G.Adj u v -> s u ≠ s v) ->
        (forall v, (L v).card = k) ->
        (Not (exists f : V -> A,
          (forall v, f v ∈ L v) /\
          (forall u v, G.Adj u v -> f u ≠ f v))) ->
        c * (2 : Real)^k * Real.sqrt (k : Real)
          <= (Fintype.card V : Real)) := by
  classical
  obtain ⟨c, hc, k0, h⟩ := ErdosAsymptotic.flagship
  refine ⟨c, hc, k0, ?_⟩
  intro k hk
  obtain ⟨h901, h629⟩ := h k hk
  constructor
  · intro A H hu hn
    have hb : ¬ ErdosAsymptotic.PropertyB H := by
      intro hp
      obtain ⟨b, hb⟩ := hp
      apply hn
      refine ⟨fun x => decide (b x = 0), ?_⟩
      intro e he
      constructor
      · obtain ⟨x, hx, hbx⟩ := hb e he 0
        exact ⟨x, hx, by simp [hbx]⟩
      · obtain ⟨y, hy, hby⟩ := hb e he 1
        exact ⟨y, hy, by simp [hby]⟩
    simpa [ErdosAsymptotic.scale, mul_assoc] using
      (h901 H hu hb)
  · intro V A inst G L hg hu hn
    have hg' : G.IsBipartite := by
      obtain ⟨s, hs⟩ := hg
      refine ⟨fun v => if s v then 0 else 1, ?_⟩
      intro u v huv
      have hne := hs u v huv
      cases hu' : s u <;> cases hv' : s v <;>
        simp_all
    have hn' : ¬ ErdosAsymptotic.ListColorable G L := by
      intro hp
      obtain ⟨f, hf⟩ := hp
      exact hn ⟨fun v => f v, hf,
        fun u v huv => f.valid huv⟩
    simpa [ErdosAsymptotic.scale, mul_assoc] using
      (h629 G L hg' hu hn')

#print axioms independent_fixed_coefficient
namespace Independent
open Barrier

/-- Both existence statements with a common threshold. No internal rank
experiment, minimum, colouring predicate or auxiliary constants occur. -/
theorem simultaneous :
    ∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∀ (V : Type) (H : Finset (Finset V)),
        (∀ e ∈ H, e.card = n) →
        (H.card : ℝ) ≤ C * 2^n * Real.sqrt (n : ℝ) →
        ∃ b : V → Bool, ∀ e ∈ H,
          (∃ x ∈ e, b x = true) ∧ (∃ y ∈ e, b y = false)) ∧
      (∀ (V A : Type) [Fintype V] (G : SimpleGraph V) (L : V → Finset A),
        (∃ b : V → Bool, ∀ x y, G.Adj x y → b x ≠ b y) →
        (∀ x, (L x).card = n) →
        (Fintype.card V : ℝ) ≤ C * 2^n * Real.sqrt (n : ℝ) →
        ∃ f : V → A, (∀ x, f x ∈ L x) ∧ ∀ x y, G.Adj x y → f x ≠ f y) := by
  intro C hC
  obtain ⟨a,ha⟩ := hypergraphs_exact.mp erdos901 C hC
  obtain ⟨b,hb⟩ := lists_exact.mp erdos629 C hC
  exact ⟨max a b,fun n hn => ⟨ha n ((le_max_left _ _).trans hn),
    hb n ((le_max_right _ _).trans hn)⟩⟩

/-- A separate check of strictness using obstructions attaining both minima. -/
theorem strict_minima :
    ∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n ≥ N,
      C * 2^n * Real.sqrt n < (Barrier.m n : ℝ) ∧
      C * 2^n * Real.sqrt n < (Barrier.Nlist n : ℝ) := by
  intro C hC
  obtain ⟨N,hN⟩ := simultaneous C hC
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨h₁,h₂⟩ := hN n hn
  constructor
  · obtain ⟨V,H,hu,hb,he⟩ := m_attained n
    rw [← he]
    apply lt_of_not_ge
    intro hle
    obtain ⟨b,h⟩ := h₁ V H hu hle
    refine hb ⟨fun x => if b x then 0 else 1,fun e he' j => ?_⟩
    obtain ⟨⟨x,hx,ht⟩,y,hy,hf⟩ := h e he'
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact ⟨x,hx,by simp [ht]⟩
    exact ⟨y,hy,by simp [hf]⟩
  obtain ⟨V,A,inst,G,L,hg,hl,hb,hv⟩ := order_attained n
  rw [← hv]
  apply lt_of_not_ge
  intro hle
  obtain ⟨b,h⟩ := hg
  have hp : ∃ s : V → Bool, ∀ x y, G.Adj x y → s x ≠ s y := by
    refine ⟨fun x => decide (b x = 0),fun x y hxy => ?_⟩
    have hne : b x ≠ b y := h hxy
    simp only [ne_eq,decide_eq_decide]
    omega
  obtain ⟨f,hf,hv'⟩ := h₂ V A G L hp hl hle
  exact hb ⟨SimpleGraph.Coloring.mk f (fun {x y} hxy => hv' x y hxy),hf⟩

end Independent

namespace Independent
open Filter

/-- Divergence in the exactly-three and numbered-graph conventions. -/
theorem numbered_divergence :
    Tendsto (fun n : ℕ => (↑(sInf (threeSizes n)) : ℝ) /
      ((2:ℝ)^n * Real.sqrt n)) atTop atTop ∧
    Tendsto (fun n : ℕ => (↑(sInf (numberedOrders n)) : ℝ) /
      ((2:ℝ)^n * Real.sqrt n)) atTop atTop := by
  constructor
  · refine Barrier.flagship.1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [(numbered_minima n hn).1]
  refine Barrier.flagship.2.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [(numbered_minima n hn).2]

end Independent
