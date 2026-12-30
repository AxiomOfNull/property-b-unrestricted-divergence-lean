import Barrier.Localization

noncomputable section
namespace Barrier.Product
open Real Series ErdosAsymptotic.Grid

/-- Uniform finite obstruction for arbitrary indexed lists. The anchor and
the center are sampled independently, but P can depend on both experiments. -/
theorem list_obstruction {a K c C D₀ A b ε : ℝ}
    (ha : 0 < a) (hK : 0 < K) (hc : 0 < c) (hC : 0 < C) (hd : 0 < D₀)
    (hA : 0 ≤ A) (hb : 0 < b) (he : 0 < ε) :
    ∃ η D F H : ℝ, ∃ k : ℕ,
      Scales (scaleFactor a K c C D₀) c A (priceBound a K) b ε η D F H k ∧
      ∀ A₁ A₂ : ℝ, 0 < A₁ → ∃ N : ℝ, 0 < N ∧
      ∀ {V R Y : Type} [Fintype V] [DecidableEq V] [Fintype R] [Fintype Y]
        (π₀ : Law Y) (ν : Y → Law R) (E : Y → R → Finset V)
        (σ : Law (Finset V)) (P : Y → Finset V → Prop) (n : ℝ)
        (d : Y × R → R → ℝ),
        N ≤ n → Array.Sampled σ n a K A₁ A₂ →
        SelfBound (π₀.joint ν) (anchor E) a K →
        (∀ v, Array.marginal (π₀.joint ν) (anchor E) v ≤ D₀*D/n) →
        (∀ y i, ((E y i).card:ℝ) ≤ n) → Directed π₀ ν E d n H C →
        7*c*n ≤ onEvent π₀ σ P (fun y => yieldCount (ν y) (E y)) →
        A*η + c/(6*H*k) < onEvent π₀ σ P (fun y s => 1-rate (ν y) (E y) s) := by
  have ht : 0 < volumeCap C c := by unfold volumeCap; positivity
  have hu : 0 < areaCap C c := by unfold areaCap squareCap; positivity
  have hl : 1 ≤ scaleFactor a K c C D₀ := length_ge ha hK ht hu hd
  obtain ⟨η,D,F,H,k,hs,hh⟩ := no_short_lists ha hK hc hl hA hb he
  refine ⟨η,D,F,H,k,hs,?_⟩
  intro A₁ A₂ hA₁
  obtain ⟨N,hN,hh⟩ := hh A₁ A₂ hA₁
  refine ⟨max N (K/a/c),lt_max_of_lt_left hN,?_⟩
  intro V R Y _ _ _ _ π₀ ν E σ P n d hn hσ hj hv hr ht' hg
  obtain ⟨hn,hn'⟩ := max_le_iff.mp hn
  have hn₀ := hN.trans_le hn
  have hH := zero_lt_one.trans_le hs.large
  obtain ⟨bad,hbad,hctrl⟩ := localization ht' hc hC hn₀ hH
  by_contra! hz
  let Q y (s : Finset V) := P y s ∧ (s.card:ℝ) ≤ n
  have heq (f : Y → Finset V → ℝ) : onEvent π₀ σ Q f = onEvent π₀ σ P f :=
    congrArg π₀.avg (funext fun y => hσ.clip (P y) (f y))
  rw [← heq] at hz hg
  have ht₀ := short_mass π₀ ν E σ Q ha hK hc ht hu hd hn₀
    ((div_le_iff₀' hc).mp hn') hs.big hs.envelope hσ.self hj hv (fun _ _ hp => hp.2)
    bad hbad hctrl (hz.trans (small_error hc hK hA hs)) hg
  have hlt := hh π₀ ν E σ (fun y s => Q y s ∧ smallList ν H n y)
    n hn hσ hj hr (fun y s hp => hp.2) ht₀
  apply hlt.not_ge
  refine le_trans ?_ hz
  refine π₀.mono fun y => σ.mono fun s => ?_
  by_cases hp : Q y s ∧ smallList ν H n y
  · rw [bit_pos hp,bit_pos hp.1]
  · rw [bit_neg hp,zero_mul]
    exact mul_nonneg (bit_nn _) (sub_nonneg.mpr (unit_interval _ _ _).2)

end Barrier.Product
