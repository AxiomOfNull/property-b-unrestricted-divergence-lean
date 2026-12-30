import Barrier.Expense
import Barrier.Reindex
import Barrier.Targets

noncomputable section
namespace Barrier
open Finset ErdosAsymptotic.Grid Rows Arena Real Plant
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

/-- Finite data to be constructed from a restricted counterexample.
Every error price refers to clocks, sets and weights. The event on the
left of the last inequality is a first-level matching event. -/
def Realization (S : Restrict.Board V I) (a K α p n η X H A₁ A₂ : ℝ) : Prop :=
  ∃ (R C J Y U : Type) (_ : Fintype R) (_ : Fintype C) (_ : DecidableEq C)
    (_ : Fintype U) (D L m g l : ℕ) (_ : NeZero D)
    (M : System V (Fin D) R) (N : System V (Fin D) I) (b r : V → ℕ)
    (F : C → Finset V) (μ : Law C) (w : R → ℝ) (q : ℕ → ℝ)
    (Z : Fin L → ℝ) (G : Finset J) (Yt : J → Stage V I) (row : I → Prop)
    (B : Y → V → ℝ) (σ : Sign.Screen Y U (Sign.kernel B univ))
    (z : U → V → Bool) (P : U → Prop) (E : Expense N r α n L m G Yt σ P),
    N.edge = S.edge ∧
    RegularGrid M b r F μ w q L a K α n η X H A₁ A₂ ∧
    (∀ c, velocity r (F c) ≤ 2*n) ∧
    (∀ c (t : Fin L) (j : Fin l), -(∑ v ∈ F c, delta M (back g t j) v) ≤ Z t) ∧
    (∀ t : Fin L, ∀ c, (l:ℝ)*(6*n/D*exp (Z t))*(1/2:ℝ)^(F c).card = q t.val * μ.p c) ∧
    rowBudget M / (M.limit+1:ℝ) ≤ α*p ∧
    Interior N b r m L ∧ Sign.Full B σ z ∧
    N.time = M.time ∧ N.fresh = M.fresh ∧
    (∀ i ∈ N.rows, row i → ∃ j ∈ M.rows, N.edge i = M.edge j) ∧
    indexable G Yt L l g ∧
    (∀ i ∈ G, (Yt i).Covers N row (∃ c, F c = (Yt i).F)) ∧
    E.total + p ≤ pr (occurs N L G Yt)

/-- The simultaneous-event hypothesis has been removed. -/
theorem no_realization {a K α p d ε : ℝ} (ha : 0 < a) (hK : 0 < K) (hα : 0 < α)
    (hp : 0 < p) (hb : 0 < d) (he : 0 < ε) :
    ∃ u η X B H : ℝ, ∃ k : ℕ, 0 < u ∧ u ≤ 1 ∧
      Scales (envelopeK a K α (tolerance α p) u) (gain u α) (discount (tolerance α p) K u)
        (Product.priceBound a (ceiling (tolerance α p) K u)) d ε η X B H k ∧
      ∀ A₁ A₂ : ℝ, 0 < A₁ → ∃ n₀ : ℝ, 0 < n₀ ∧ ∀ n ≥ n₀,
      ∀ {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] (S : Restrict.Board V I),
        ¬ Realization S a K α p n η X H A₁ A₂ := by
  obtain ⟨u,η,X,B,H,k,hu,hu',hs,h⟩ := no_supply ha hK hα hp hb he
  refine ⟨u,η,X,B,H,k,hu,hu',hs,fun A₁ A₂ hA => ?_⟩
  obtain ⟨n₀,h₀,hn⟩ := h A₁ A₂ hA
  refine ⟨n₀,h₀,?_⟩
  intro n hlarge V I _ _ _ S hS
  obtain ⟨R,C,J,Y,U,_,_,_,_,D,L,m,g,l,_,M,N,b,r,F,μ,w,q,Z,G,Yt,row,B',σ,z,P,E,
    _,hg,hv,ht,hbal,hbud,hcl,hfull,hτ,hf,hr,hi,hc,ha'⟩ := hS
  let Q := fun i => ∃ c, F c = (Yt i).F
  have hcost := E.pays hα (h₀.trans_le hlarge) row Q hc hcl hfull
  have hcov (x : V → Fin D) := supply_cover M N F G Yt hi row hτ hf hr (r:=r) (α:=α) (n:=n) (x:=x)
  have hh := hn M b r F μ w q n Z l (fun i : C × Fin L × Fin l => i.2.2)
    (fun i => i.1) (fun i => back g i.2.1 i.2.2) (fun i => i.2.1.val+1-g)
    (fun i => i.2.1) (supply N G Yt r α n row Q) hlarge hg hv
    (fun i => (Nat.sub_le _ _).trans i.2.1.isLt.le) (fun _ => Nat.sub_le _ _)
    (fun i => ht _ _ _) hbal (fun _ _ h => h) hcov hbud
  linarith only [hh,hcost,ha']

end Barrier
