module
public import Asymptotic.SmallTerm
public import Asymptotic.EmptyTrace
public import Asymptotic.Parameters

@[expose] public section
noncomputable section
namespace ErdosAsymptotic.Colour
open Grid Late Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {k N a b step J : ℕ} {H : Finset (Finset V)}

def smallAt (H : Finset (Finset V)) (B : Finset V) (s J step : ℕ) (r : V → Fin N) : Prop :=
  let t := tick ∘ r
  ∃ x ∈ B, t x = s ∧ (∀ z ∈ B, z ≠ x → s < t z) ∧
    (group B t (s+J*step)).card < J ∧ ∃ S ∈ tails H B x, ∃ y,
    t y ≤ s+3*J*step ∧ ∀ z ∈ S, z ≠ y → t z ≤ s

def smallEvent (H : Finset (Finset V)) (a J step : ℕ) (r : V → Fin N) : Prop :=
  ∃ B ∈ H, ∃ i ∈ range (200*J*step), smallAt H B (a+i+1) J step r

theorem small_aggregate [NeZero N] (hu : Uniform k H)
    (cfg : Setup k (Fintype.card V) N step J a b) :
    E (fun r : V → Fin N => bit (smallEvent H a J step r)) ≤
      2080000 * (H.card:ℝ)^2 * (1/4:ℝ)^k / k := by
  let Q (p : Finset V × ℕ) := smallAt (N := N) H p.1 (a+p.2+1) J step
  let F := H ×ˢ range (200*J*step)
  let c := (H.card:ℝ)/N * (1/4:ℝ)^(k-1) * (1+12*(J:ℝ)) * Real.exp (-(J:ℝ)/10)
  have hk := cfg.hk
  have hj := cfg.hj
  refine le_trans (cover_cost F Q c ?_ ?_) ?_
  · rintro r ⟨B,hB,i,hi,h⟩
    exact ⟨(B,i),mem_product.mpr ⟨hB,hi⟩,h⟩
  · rintro ⟨B,i⟩ hi
    obtain ⟨hB,hi⟩ := mem_product.mp hi
    have hi' := mem_range.mp hi
    have hb := cfg.hb
    have ht := cfg.upper
    have h₁ := Nat.mul_le_mul_right step (by omega : 3*J ≤ 4*J)
    have h₂ : (N:ℝ)/4 ≤ ((a+i+1:ℕ):ℝ) := by
      push_cast
      linarith [cfg.low,show 0 ≤ (J:ℝ)*step by positivity, Nat.cast_nonneg (α := ℝ) i]
    exact small_term hu (hu B hB) hk hj cfg.hn cfg.hs h₂ (by omega)
  · unfold F c
    rw [card_product,card_range]
    have hJ : (1:ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
    have he : (1/4:ℝ)^(k-1) = 4 * (1/4:ℝ)^k := by
      conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k),pow_succ]
      ring
    have hs := cfg.hs
    have hkp : 0 < k := by omega
    rw [cfg.hn,he]
    push_cast
    convert mul_le_mul_of_nonneg_left (poly_exp hJ)
      (by positivity : 0 ≤ (800:ℝ)*(H.card:ℝ)^2*(1/4:ℝ)^k/k) using 1
    · field_simp
      ring
    · ring

end ErdosAsymptotic.Colour
