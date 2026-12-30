import Barrier.Region

noncomputable section
namespace Barrier.Plant
open Finset ErdosAsymptotic.Grid Series Real
variable {V R : Type} [Fintype V] [DecidableEq V] (T : Finset R) (A : R → Finset V)
  (r : V → ℝ) (S : Finset V)

def Contacts (F : Finset V) (α n : ℝ) :=
  ∃ B : Finset V, α*n ≤ B.card ∧ ∀ v ∈ B, ∃ i ∈ ready T A S, A i ∩ F = {v}

omit [Fintype V] in
theorem labels {F : Finset V} {α n : ℝ} (hc : Contacts T A S F α n) :
    α*n ≤ ((spanSet T A S ∩ F).card:ℝ) ∧ α*n ≤ (ready T A S).card := by
  classical
  obtain ⟨B,hB,h⟩ := hc
  constructor
  · refine hB.trans (Nat.cast_le.mpr (card_le_card ?_))
    intro v hv
    obtain ⟨i,hi,he⟩ := h v hv
    obtain ⟨hh,hf⟩ := mem_inter.mp (he.symm ▸ mem_singleton_self v : v ∈ A i ∩ F)
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,hi,hh⟩,hf⟩
  · let g := fun i => A i ∩ F
    have hsub : B.image singleton ⊆ (ready T A S).image g := by
      intro s hs
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
      obtain ⟨i,hi,he⟩ := h v hv
      exact mem_image.mpr ⟨i,hi,he⟩
    have hh := (card_le_card hsub).trans card_image_le
    rw [card_image_of_injective _ (by intro x y hxy; simpa using hxy)] at hh
    exact hB.trans (Nat.cast_le.mpr hh)

theorem floor_cost (hr : ∀ v, 1 ≤ r v) {b α n : ℝ} (hb : 0 < b) (hn : 1 < α*n)
    {F : Finset V} (hc : Contacts T A S F α n) : 1/8 ≤ expenses T A r S b := by
  obtain ⟨B,hB,h⟩ := hc
  obtain ⟨v,hv,w,hw,hne⟩ := one_lt_card.mp (by exact_mod_cast hn.trans_le hB : 1 < B.card)
  obtain ⟨i,hi,he⟩ := h v hv
  obtain ⟨j,hj,hf⟩ := h w hw
  obtain ⟨hx,hy⟩ := mem_inter.mp (he.symm ▸ mem_singleton_self v : v ∈ A i ∩ F)
  refine varying T A r S hr hb v hi hj hx fun hh => hne ?_
  exact mem_singleton.mp (hf ▸ mem_inter.mpr ⟨hh,hy⟩ : v ∈ ({w} : Finset V))

def Keep (n u p : ℝ) := n + u*n^2 ≤ (spanSet T A S).card ∧ u^4 ≤ p

theorem small_cost {n u p H : ℝ} (hn : 0 < n) (hu : 0 < u) (hu' : u ≤ 1) (hH : 1 ≤ H)
    (hN : 1 ≤ n*u) (hr : ∀ v, 1 ≤ r v) (hs : ∀ i ∈ T, ((A i).card:ℝ) ≤ n)
    (hne : (ready T A S).Nonempty) (hf : 1/8 ≤ expenses T A r S (n^2))
    (hp : p ≤ H * (((spanSet T A S).card:ℝ)/n^2)^4)
    (hsmall : ¬Keep T A S n u p) :
    p*n^2 ≤ 128*H*u^2*expenses T A r S (n^2) := by
  let W : ℝ := (spanSet T A S).card
  have hH' := zero_lt_one.trans_le hH
  have hq : 0 < n^2 := by positivity
  by_cases h : n+u*n^2 ≤ W
  · have hh : p ≤ u^4 := le_of_not_ge fun ht => hsmall ⟨h,ht⟩
    have hc := paid_large T A r S hr hn hu.le hu' hs h hne
    refine (mul_le_mul_of_nonneg_right hh hq.le).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by positivity))
    linarith only [mul_le_mul_of_nonneg_right hH (show 0 ≤ u^4*n^2 by positivity),
      show 0 ≤ u^4*n^2 by positivity]
  refine (mul_le_mul_of_nonneg_right hp hq.le).trans ?_
  change H * (W/n^2)^4 * n^2 ≤ _
  by_cases hh : W ≤ 2*n
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (by positivity))
    calc
      _ ≤ H * (2*n/n^2)^4 * n^2 := by have : 0 ≤ W := by unfold W; positivity
                                      gcongr
      _ = 16*H*(1/n)^2 := by field_simp; ring
      _ ≤ 16*H*u^2 := by gcongr; exact (div_le_iff₀' hn).mpr hN
      _ = _ := by ring
  let z := (W-n)/n^2
  have hz : 0 ≤ z := div_nonneg (by linarith) hq.le
  have hz' : z ≤ u := (div_le_iff₀ hq).mpr (by linarith)
  have hc := paid_large T A r S hr hn hz (hz'.trans hu') hs
    (by change n+z*n^2 ≤ W; unfold z; rw [div_mul_cancel₀ _ hq.ne']; linarith) hne
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by positivity))
  have hW : 0 ≤ W/n^2 := by unfold W; positivity
  have hw : W/n^2 ≤ 2*z := by unfold z; rw [← mul_div_assoc]; gcongr; linarith
  calc
    _ ≤ H * (2*z)^4 * n^2 := by gcongr
    _ ≤ 128*H*z^2*(n^2*(z/2)^2) := by
      linarith only [show 0 ≤ H*z^4*n^2 by positivity]
    _ ≤ _ := by gcongr

end Barrier.Plant
