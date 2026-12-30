import Barrier.LocalBudget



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

variable {C : Type}
structure Expense (M : System V (Fin D) I) (r : V → ℕ) (α n : ℝ)
    (L m : ℕ) (G : Finset J) (Z : J → Stage V I)
    (σ : Sign.Screen A₁ X (Sign.kernel B univ)) (P : X → Prop) where
  x : ℝ
  δ : ℝ
  cap : ℝ
  scale : ℝ
  localW : J → V × I → ℝ
  signW : J → V × I → ℝ
  index : J → V × I → A₁
  fine : 200*(∑ v, (r v:ℝ)) ≤ D
  profile : Profile M r 0 x (fun _ => false)
  depth : |2*(m:ℝ)/D| ≤ 49/50
  span : |δ| ≤ 1/200
  locals : ∀ i ∈ G, (Z i).localCost M r α n L cap scale (localW i)
  signs : ∀ i ∈ G, (Z i).signCost M r L cap scale x δ (signW i)
  bias : ∀ i ∈ G, ∀ y ∈ pairs ((Z i).rejected M) (Z i).F, B (index i y) =
    biasPair (Z i).F (M.edge y.2) M.fresh (2*(m:ℝ)/D)

namespace Expense
variable {α n : ℝ} {G : Finset J} {Z : J → Stage V I} {P : X → Prop}
    (E : Expense M r α n L m G Z σ P)

def total :=
  (∑ i ∈ G, (Z i).localBound M r α n E.cap E.scale (E.localW i)) +
    (σ.μ.avg (fun a => bit (¬ P a)) + ∑ i ∈ G,
      (Z i).signBound M r E.cap E.scale (E.signW i) σ P E.δ (E.index i))

theorem pays (ha : 0 < α) (hn : 0 < n) (row : I → Prop) (good : J → Prop)
    (hf : ∀ i ∈ G, (Z i).Covers M row (good i))
    (ht : Interior M b₀ r m L) (hs : Sign.Full B σ z) :
    pr (occurs M L G Z) ≤ E.total + pr (supply M G Z r α n row good) := by
  refine (gather ha hn r G Z row good hf ht hs P).trans (add_le_add ?_ le_rfl)
  exact add_le_add
    (sum_le_sum fun i hi => (Z i).local_paid M r α n (Interior.band M ht) E.fine (E.locals i hi))
    (add_le_add le_rfl (sum_le_sum fun i hi => (Z i).sign_paid M r ht E.fine E.profile
      E.depth E.span (E.signs i hi) hs P (E.index i) (E.bias i hi)))

end Expense
end Barrier.Arena
