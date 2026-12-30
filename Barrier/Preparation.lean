import Barrier.Cuts

noncomputable section
namespace Barrier
open ErdosAsymptotic Restrict Factory Finset

/-- Failure of either target would survive the restriction at *every*
width tolerance and defeat all mesh, row, sign and cost selections in Prepared. -/
theorem unpaid (hfail : ¬ Goal901 ∨ ¬ Goal629) :
    ∃ C : ℝ, 0 < C ∧
    ∀ A a K α p d ε m : ℝ, 40*C ≤ A → 0 < a → 0 < K → 0 < α → 0 < p → 0 < d → 0 < ε → 0 < m →
    ∃ u η X B H : ℝ, ∃ k : ℕ, Chosen a K α p d ε u η X B H k ∧
    ∀ N : ℕ, ∃ n ≥ N, 0 < n ∧
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : Finset (Finset V)),
      Uniform n T ∧ ¬ PropertyB T ∧ (T.card:ℝ) < C*scale n ∧
      ∀ g : ℝ, 0 < g → g ≤ 1 →
      ∃ q : Rates, ∃ S : Board V (↥T), Pruned q S A n η X B g ∧
        ¬ Prepared S q n A a K α p m g η H := by
  obtain ⟨C,hC,h⟩ := failure_forces hfail
  refine ⟨C,hC,fun A a K α p d ε m hA ha hK hα hp hd he hm => ?_⟩
  obtain ⟨u,η,X,B,H,k,hs,hn⟩ := h A a K α p d ε hA ha hK hα hp hd he
  have hx : 0 < X := zero_lt_one.trans_le hs.2.2.big
  refine ⟨u,η,X,B,H,k,hs,fun N => ?_⟩
  obtain ⟨n,hl,hpos,V,hv,hdec,T,ht,hbad,hsize,hg⟩ := hn (X/m) (B/m) (by positivity) N
  refine ⟨n,hl,hpos,V,hv,hdec,T,ht,hbad,hsize,fun g h₁ h₂ => ?_⟩
  obtain ⟨q,S,hs',hno⟩ := hg g h₁ h₂
  exact ⟨q,S,hs',fun hh => hno (Factory.project S q (by linarith) hs' h₁ h₂ hm hα hp hh)⟩

/-- Open sufficient estimate. No instance of this proposition is assumed. -/
def Preparation : Prop :=
  ∀ C : ℝ, 0 < C →
  ∃ A a K α p d ε m : ℝ, 40*C ≤ A ∧ 0 < a ∧ 0 < K ∧ 0 < α ∧ 0 < p ∧ 0 < d ∧ 0 < ε ∧ 0 < m ∧
  ∀ (u η X B H : ℝ) (k : ℕ), Chosen a K α p d ε u η X B H k →
  ∃ N : ℕ, ∀ n ≥ N, 0 < n →
  ∃ g : ℝ, 0 < g ∧ g ≤ 1 ∧
  ∀ {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] (q : Rates) (S : Board V I),
    Pruned q S A n η X B g → Prepared S q n A a K α p m g η H

theorem of_preparation (h : Preparation) : Goal901 ∧ Goal629 := by
  by_contra hn
  obtain ⟨C,hC,hc⟩ := unpaid (not_and_or.mp hn)
  obtain ⟨A,a,K,α,p,d,ε,m,hA,ha,hK,hα,hp,hd,he,hm,hu⟩ := h C hC
  obtain ⟨u,η,X,B,H,k,hs,hn⟩ := hc A a K α p d ε m hA ha hK hα hp hd he hm
  obtain ⟨N,hN⟩ := hu u η X B H k hs
  obtain ⟨n,hl,hpos,V,hv,hdec,T,_,_,_,hg⟩ := hn N
  obtain ⟨g,hg₁,hg₂,hprep⟩ := hN n hl hpos
  obtain ⟨q,S,hs',hno⟩ := hg g hg₁ hg₂
  exact hno (hprep q S hs')

end Barrier
