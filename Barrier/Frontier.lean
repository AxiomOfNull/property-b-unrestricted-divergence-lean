import Barrier.OrientedData

noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Restrict

def Available (S : Board V I) (n : ℕ) (a K α p η X H A₁ A₂ : ℝ) : Prop :=
  ∃ (k U T R m J j₀ : ℕ) (_ : NeZero (size n k))
    (h : Fits n k U T R) (rows : Bool → Finset I) (lo hi : Bool → ℕ)
    (sum : hi true + hi false = 2*cut k U),
    (∀ c, lo c ≤ hi c) ∧ (∀ c, hi c+(j₀+1)*(100*k) ≤ span k U T) ∧
    100 ≤ m ∧ 4*m ≤ J ∧ failureRate S rows h hi sum lo m J j₀ ≤ 1/2 ∧
    ∀ c, ∃ allow, priced S rows n k U T R (lo c) (hi c) j₀ c a K α p η X H A₁ A₂ allow

theorem Available.realization {S : Board V I} {n : ℕ} {a K α p η X H A₁ A₂ : ℝ}
    (h : Available S n a K α p η X H A₁ A₂) (hb : S.bad) :
    Realization S a K α p n η X H A₁ A₂ := by
  obtain ⟨k,U,T,R,m,J,j₀,_,ht,rows,lo,hi,sum,hc,hu,hm,hj,hex,hcost⟩ := h
  exact realizes S rows ht sum hb hc hu hm hj hex hcost

end Barrier.Factory

namespace Barrier
open Finset ErdosAsymptotic Restrict Factory

theorem frontier (hfail : ¬ Goal901 ∨ ¬ Goal629) :
    ∃ C : ℝ, 0 < C ∧
    ∀ A a K α p d ε : ℝ, 40*C ≤ A → 0 < a → 0 < K → 0 < α → 0 < p → 0 < d → 0 < ε →
    ∃ u η X B H : ℝ, ∃ k : ℕ, Chosen a K α p d ε u η X B H k ∧
    ∀ A₁ A₂ : ℝ, 0 < A₁ → ∀ N : ℕ, ∃ n ≥ N, 0 < n ∧
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : Finset (Finset V)),
      Uniform n T ∧ ¬ PropertyB T ∧ (T.card:ℝ) < C*scale n ∧
      ∀ g : ℝ, 0 < g → g ≤ 1 →
      ∃ q : Rates, ∃ S : Board V (↥T), Pruned q S A n η X B g ∧
        ¬ Available S n a K α p η X H A₁ A₂ := by
  obtain ⟨C,hC,h⟩ := failure_forces hfail
  refine ⟨C,hC,fun A a K α p d ε hA ha hK hα hp hd he => ?_⟩
  obtain ⟨u,η,X,B,H,k,hs,hn⟩ := h A a K α p d ε hA ha hK hα hp hd he
  refine ⟨u,η,X,B,H,k,hs,fun A₁ A₂ h₁ N => ?_⟩
  obtain ⟨n,hl,hpos,V,hv,hdec,T,ht,hbad,hsize,hg⟩ := hn A₁ A₂ h₁ N
  refine ⟨n,hl,hpos,V,hv,hdec,T,ht,hbad,hsize,fun g h₁ h₂ => ?_⟩
  obtain ⟨q,S,hp,hno⟩ := hg g h₁ h₂
  exact ⟨q,S,hp,fun h => hno (h.realization hp.reduced.sound.blocked)⟩

end Barrier
