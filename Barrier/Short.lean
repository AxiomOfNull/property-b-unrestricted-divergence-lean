import Barrier.Light

noncomputable section
namespace Barrier.Product
open Real Series ErdosAsymptotic.Grid

variable {V R Y : Type} [Fintype V] [DecidableEq V] [Fintype R] [Fintype Y]
  (π₀ : Law Y) (ν : Y → Law R) (E : Y → R → Finset V)
  (σ : Law (Finset V)) (P : Y → Finset V → Prop)

def onEvent (P : Y → Finset V → Prop) (g : Y → Finset V → ℝ) :=
  π₀.avg fun y => σ.avg fun s => bit (P y s)*g y s

def Short (H n : ℝ) := ∀ y s, P y s → ∀ i, 0 < (ν y).p i → 1 ≤ H*n*(ν y).p i

theorem short_score {a K c n H : ℝ} (ha : 0 < a) (hK : 0 < K) (h : SelfBound σ id a K)
    (hc : 0 < c) (hn : 0 < n) (hH : 0 < H)
    (hs : ∀ y i, ((E y i).card:ℝ) ≤ n) (hshort : Short ν P H n)
    (hgood : 2*c*n ≤ onEvent π₀ σ P (fun y => yieldCount (ν y) (E y))) :
    c/H ≤ onEvent π₀ σ P (fun y => score (ν y) (E y) ((K/a)/(c^2*n))) := by
  let d := (K/a)/(c^2*n)
  have pt (y s) : bit (P y s) * yieldCount (ν y) (E y) s ≤
      H*n*(bit (P y s) * score (ν y) (E y) d s) + loss (ν y) (E y) d s := by
    by_cases hP : P y s
    · rw [bit_pos hP,one_mul,one_mul]
      exact charging _ _ (by positivity) (hshort y s hP) s _
    · rw [bit_neg hP,zero_mul,zero_mul,mul_zero,zero_add]
      exact Finset.sum_nonneg fun _ _ => bit_nn _
  have hh := hgood.trans (π₀.mono fun y => σ.mono (pt y))
  simp only [Law.add,Law.mul σ (H*n),Law.mul π₀ (H*n)] at hh
  have hl : π₀.avg (fun y => σ.avg (loss (ν y) (E y) d)) ≤ c*n :=
    (π₀.mono (fun y => loss_bound σ (ν y) (E y) ha hK h hc hn (hs y))).trans_eq (π₀.const _)
  rw [div_le_iff₀ hH]
  apply le_of_mul_le_mul_right _ hn
  unfold onEvent
  unfold d at hh hl
  linarith only [hh,hl]

theorem short_contradiction {a K c n H B d A η e : ℝ} {k : ℕ}
    (ha : 0 < a) (hK : 0 < K) (h : SelfBound σ id a K)
    (hc : 0 < c) (hn : 0 < n) (hH : 0 < H)
    (hs : ∀ y i, ((E y i).card:ℝ) ≤ n) (hshort : Short ν P H n)
    (hgood : 2*c*n ≤ onEvent π₀ σ P (fun y => yieldCount (ν y) (E y)))
    (hz : onEvent π₀ σ P (fun y s => 1-rate (ν y) (E y) s) ≤ A*η+e)
    (hd : d = (K/a)/(c^2*n))
    (hgap : A*k*η + B/sqrt ((k:ℝ)+1) + c/(2*H) < c/H)
    (he : k*e + k*d*B + c/(6*H) ≤ c/(2*H))
    (hu : testValue π₀ ν E d k σ ≤ penalty k d * B + c/(6*H)) : False := by
  subst d
  have hi := short_score π₀ ν E σ P ha hK h hc hn hH hs hshort hgood
  have hl := lower19 π₀ ν E σ _ k P hi hz
  unfold penalty at hu
  simp only [div_eq_mul_inv] at hu hl hgap he
  linarith only [hu,hl,hgap,he]

/-- The order of choices is uniform over the list and center laws.
The restriction-dependent vertex and pair cutoffs may be arbitrary once
the scales have been fixed. No instance occurs before the threshold. -/
theorem no_short_lists {a K c H₀ A b ε : ℝ}
    (ha : 0 < a) (hK : 0 < K) (hc : 0 < c) (hH₀ : 1 ≤ H₀)
    (hA : 0 ≤ A) (hb : 0 < b) (he : 0 < ε) :
    ∃ η D F H : ℝ, ∃ k : ℕ, Scales H₀ c A (priceBound a K) b ε η D F H k ∧
      ∀ A₁ A₂ : ℝ, 0 < A₁ → ∃ N : ℝ, 0 < N ∧
      ∀ {V R Y : Type} [Fintype V] [DecidableEq V] [Fintype R] [Fintype Y]
        (π₀ : Law Y) (ν : Y → Law R) (E : Y → R → Finset V)
        (σ : Law (Finset V)) (P : Y → Finset V → Prop) (n : ℝ),
        N ≤ n → Array.Sampled σ n a K A₁ A₂ →
        SelfBound (π₀.joint ν) (anchor E) a K →
        (∀ y i, ((E y i).card:ℝ) ≤ n) → Short ν P H n →
        2*c*n ≤ onEvent π₀ σ P (fun y => yieldCount (ν y) (E y)) →
        A*η + c/(6*H*k) < onEvent π₀ σ P (fun y s => 1-rate (ν y) (E y) s) := by
  let B := priceBound a K
  have hp : 0 < B := priceBound_pos hK
  obtain ⟨η,D,F,H,k,hs⟩ := choose_scales hH₀ hc hA hp.le hb he
  have hH : 0 < H := zero_lt_one.trans_le hs.large
  have hk := hs.many
  refine ⟨η,D,F,H,k,hs,fun A₁ A₂ hA₁ => ?_⟩
  obtain ⟨N,hN,h⟩ := statistic_bound A₂ ha hK hA₁ (show 0 < c/(6*H) by positivity) k
  let M := k*(K/a)/c^2*B/(c/(6*H))
  refine ⟨max N M,hN.trans_le (le_max_left _ _),?_⟩
  intro V R Y _ _ _ _ π₀ ν E σ P n hn had hj hsize hshort hgood
  have hn' := hN.trans_le ((le_max_left _ _).trans hn)
  by_contra! hz
  have hh : k * ((K/a)/(c^2*n))*B ≤ c/(6*H) := by
    rw [show k * ((K/a)/(c^2*n))*B = (k*(K/a)/c^2*B)/n by field_simp]
    rw [div_le_iff₀ hn',mul_comm (c/(6*H)) n]
    exact (div_le_iff₀ (by positivity : 0 < c/(6*H))).mp ((le_max_right _ _).trans hn)
  have h₀ : (k:ℝ)*(c/(6*H*k)) = c/(6*H) := by field_simp
  have h₁ : 3*(c/(6*H)) = c/(2*H) := by ring
  exact short_contradiction π₀ ν E σ P ha hK had.self hc hn' hH hsize hshort hgood hz rfl
    (hs.gap H hH le_rfl) (by linarith only [hh,h₀,h₁])
    (h π₀ ν E σ n _ ((le_max_left _ _).trans hn) (by positivity) had hj)

end Barrier.Product
