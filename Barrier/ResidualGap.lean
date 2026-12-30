import Barrier.Realization

noncomputable section
namespace Barrier
open Finset ErdosAsymptotic Restrict Rows Real Plant

def Chosen (a K α p d ε u η X B H : ℝ) (k : ℕ) :=
  0 < u ∧ u ≤ 1 ∧
  Scales (envelopeK a K α (tolerance α p) u) (gain u α) (discount (tolerance α p) K u)
    (Product.priceBound a (ceiling (tolerance α p) K u)) d ε η X B H k

/-- A precise necessary consequence of failure of either divergence statement.
The n threshold, the degree parameters and the width tolerance are all
chosen before the signed restriction. -/
theorem failure_forces (hfail : ¬ Goal901 ∨ ¬ Goal629) :
    ∃ C : ℝ, 0 < C ∧
    ∀ A a K α p d ε : ℝ, 40*C ≤ A → 0 < a → 0 < K → 0 < α → 0 < p → 0 < d → 0 < ε →
    ∃ u η X B H : ℝ, ∃ k : ℕ, Chosen a K α p d ε u η X B H k ∧
    ∀ A₁ A₂ : ℝ, 0 < A₁ → ∀ N : ℕ, ∃ n ≥ N, 0 < n ∧
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : Finset (Finset V)),
      Uniform n T ∧ ¬ PropertyB T ∧ (T.card:ℝ) < C*scale n ∧
      ∀ g : ℝ, 0 < g → g ≤ 1 →
      ∃ q : Rates, ∃ S : Board V (↥T), Pruned q S A n η X B g ∧
        ¬ Realization S a K α p n η X H A₁ A₂ := by
  classical
  obtain ⟨C,hC,h⟩ := counterexamples.mp (fun h => hfail.elim
    (fun hh => hh h) (fun hh => hh (goals_equivalent.mp h)))
  refine ⟨C,hC,fun A a K α p d ε hA ha hK hα hp hd he => ?_⟩
  obtain ⟨u,η,X,B,H,k,hu,hu',hs,hn⟩ := no_realization ha hK hα hp hd he
  refine ⟨u,η,X,B,H,k,⟨hu,hu',hs⟩,fun A₁ A₂ h₁ N => ?_⟩
  obtain ⟨n₀,h₀,hno⟩ := hn A₁ A₂ h₁
  have hη := hs.positive
  obtain ⟨l,hl⟩ := exists_nat_gt (max n₀ (X/(2*η)))
  obtain ⟨n,hn,V,inst,T,ht,hbad,hsize⟩ := h (max N l)
  have hbig := hl.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
  have hn' := (le_max_left _ _).trans hbig.le
  have hpos : 0 < n := by exact_mod_cast h₀.trans_le hn'
  have hfit := (div_le_iff₀ (by positivity : 0 < 2*η)).mp ((le_max_right _ _).trans hbig.le)
  refine ⟨n,(le_max_left _ _).trans hn,hpos,V,inst,inferInstance,T,ht,hbad,hsize,fun g hg hg' => ?_⟩
  obtain ⟨q,S,hr⟩ := signed_restriction T ht hbad hC hA hsize.le hpos hη
    (le_trans hs.small.le (min_le_right _ _)) (zero_lt_one.trans_le hs.big) hs.pair
    (by linarith only [hfit]) hg hg'
  exact ⟨q,S,hr,hno n hn' S⟩

end Barrier
