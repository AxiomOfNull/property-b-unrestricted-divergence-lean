module
public import Asymptotic.TerminalSum
public import Asymptotic.Overlaps
public import Asymptotic.SumAll
public import Asymptotic.Endpoint

@[expose] public section
noncomputable section
namespace ErdosAsymptotic.Colour
open Grid Finset Late
variable {V : Type} [Fintype V] [DecidableEq V]
  {k N a b step J : ℕ} {H : Finset (Finset V)}

private theorem bit_cost {p q r s u v w : Prop}
    (h : p → q ∨ r ∨ s ∨ u ∨ v ∨ w) :
    bit p ≤ bit q + (bit r + bit s) + bit u + bit v + bit w := by
  by_cases hp : p
  · rw [bit_pos hp]
    rcases h hp with h|h|h|h|h|h <;> rw [bit_pos h] <;>
      linarith only [bit_nn q,bit_nn r,bit_nn s,bit_nn u,bit_nn v,bit_nn w]
  · rw [bit_neg hp]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (bit_nn _)
      (add_nonneg (bit_nn _) (bit_nn _))) (bit_nn _)) (bit_nn _)) (bit_nn _)

/-- The small terminal group uses a strict minimum only after collisions
have been excluded. The other terminal alternative needs no tie-breaking. -/
theorem exceptional_split [NeZero N] (hb : b = a + 200*J*step) (H : Finset (Finset V)) :
    E (fun r : V → Fin N => bit (exceptional H a b J step (tick ∘ r))) ≤
      E (fun r : V → Fin N => bit (¬ Function.Injective (tick ∘ r))) +
      (E (fun r : V → Fin N => bit (∃ A ∈ H, ∀ y ∈ A, tick (r y) ≤ a+30*J*step)) +
       E (fun r : V → Fin N => bit (∃ A ∈ H, ∀ y ∈ A, b < tick (r y)+20*J*step))) +
      E (fun r : V → Fin N => let t := tick ∘ r
        bit (∃ B ∈ H, ∃ x ∈ B, (∀ y ∈ B, t x ≤ t y) ∧
          a+20*J*step < t x ∧ t x+20*J*step ≤ b ∧
          (∃ A ∈ H, (∀ z ∈ A, t z ≤ t x+3*J*step) ∧ 1 < (A ∩ B).card))) +
      E (fun r : V → Fin N => bit (emptyEvent H a b J step r)) +
      E (fun r : V → Fin N => bit (smallEvent H a J step r)) := by
  simp only [← E_add]
  apply E_mono
  intro r
  apply bit_cost
  intro hr
  by_cases inj : Function.Injective (tick ∘ r)
  case neg => exact Or.inl inj
  right
  rcases (Or.resolve_left hr (not_not.mpr inj)) with early | late |
    ⟨B,hB,x,hx,hm,hl,hh,ho | ht⟩
  · exact Or.inl early
  · exact Or.inr (Or.inl late)
  · exact Or.inr (Or.inr (Or.inl ⟨B,hB,x,hx,hm,hl,hh,ho⟩))
  right; right; right
  rcases ht with ⟨hg,v,_,hv,ht⟩ | ht
  · right
    have he := inj hv
    subst v
    simp only [Function.comp_apply] at hl hh
    refine ⟨B,hB,tick (r x)-a-1,mem_range.mpr (by omega),?_⟩
    rw [show a+(tick (r x)-a-1)+1 = tick (r x) by omega]
    exact ⟨x,hx,rfl,fun z hz hne =>
      lt_of_le_of_ne (hm z hz) (fun eq => hne (inj eq.symm)),hg,ht⟩
  · exact Or.inl ⟨B,hB,x,hx,hm,hl,hh,ht⟩

theorem scale_normalized (hk : 0 < k) : (scale k)^2 * (1/4:ℝ)^k / k = 1 := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  unfold scale
  rw [mul_pow,Real.sq_sqrt hk'.le,← pow_mul,mul_comm k 2,pow_mul,mul_right_comm,← mul_pow]
  norm_num [hk'.ne']

/-- Uniform estimate on the full cover. There is no restriction on the
size of the family. The mesh and window parameters are supplied by setup_exists. -/
theorem cover_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
    {H : Finset (Finset V)} {k N step J a b : ℕ} [NeZero N],
    Uniform k H → Setup k (Fintype.card V) N step J a b →
    E (fun r : V → Fin N => bit (exceptional H a b J step (tick ∘ r))) +
      (∑ B ∈ H, ∑ j ∈ Icc 10 J, ∑ I : Bool, ∑ i ∈ range (b - 20*J*step - a),
        E (fun r : V → Fin N => bit (phase H B (a+i+1) j step I r))) ≤
      1/2 + C * (H.card:ℝ)^2 * (1/4:ℝ)^k / k := by
  obtain ⟨D,hD,hov⟩ := overlaps
  obtain ⟨F,hF,hsum⟩ := sum_all
  refine ⟨D+F+4160000,by linarith,?_⟩
  intro V _ _ H k N step J a b _ hu cfg
  have hk := cfg.hk
  have hj := cfg.hj
  have hs := cfg.hs
  have hb := cfg.hb
  have hw := cfg.upper
  have hw' : b+J*step+step < N := by
    rw [Nat.mul_assoc 4] at hw
    have : step ≤ J*step := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hl := cfg.low
  have ha : J*step ≤ a := by
    exact_mod_cast (show (J:ℝ)*step ≤ a by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hsum' := hsum hu (by omega) hj cfg.hjk cfg.hn hs hl cfg.hv
    (by omega : a ≤ b) hw' cfg.win
  refine (add_le_add (b := 1/2 + (D+4160000)*(H.card:ℝ)^2*(1/4:ℝ)^k/k)
    ?_ hsum').trans_eq (by ring)
  by_cases hsize : (H.card:ℝ) ≤ scale k
  · have h₁ := (Discard.collision (V := V) (N := N)).trans cfg.collision
    have h₂ := endpoints hu cfg hsize
    have h₃ := hov hu (by omega) hj cfg.hn hs hb hw cfg.cost
    have h₄ := empty_aggregate hu hk hj cfg.hn hs hb ha hw
    have h₅ := small_aggregate hu cfg
    exact (exceptional_split hb H).trans ((add_le_add (add_le_add
      (add_le_add (add_le_add h₁ h₂) h₃) h₄) h₅).trans_eq (by ring))
  · refine le_trans (b := (1:ℝ)) ?_ ?_
    · refine le_trans ?_ (E_const (Ω := V → Fin N) 1).le
      apply E_mono
      intro r
      unfold bit
      split <;> norm_num
    · have ht : (scale k)^2 ≤ (H.card:ℝ)^2 :=
        pow_le_pow_left₀ (by unfold scale; positivity) (le_of_not_ge hsize) 2
      have hr : (scale k)^2 ≤ (D+4160000)*(H.card:ℝ)^2 :=
        ht.trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith))
      refine le_trans (scale_normalized (k := k) (by omega)).symm.le ?_
      exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr
        (by positivity)) (by positivity)) (le_add_of_nonneg_left (by norm_num))

/-- A bad family forces the entire rank space into the cover. -/
theorem obstruction : ∃ C : ℝ, 1 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
    {k : ℕ} {H : Finset (Finset V)}, thresholdK ≤ k → Uniform k H → ¬ PropertyB H →
      1 ≤ 1/2 + C * (H.card:ℝ)^2 * (1/4:ℝ)^k / k := by
  obtain ⟨C,hC,h⟩ := cover_bound
  refine ⟨C,hC,?_⟩
  intro V _ _ k H hk hu bad
  obtain ⟨N,step,J,a,b,cfg⟩ := setup_exists hk (Fintype.card V)
  have hk' := cfg.hk
  have : NeZero N := ⟨by rw [cfg.hn]; exact (Nat.mul_pos (by omega) cfg.hs).ne'⟩
  exact (bad_cover bad cfg.hs cfg.hj).trans (h hu cfg)

end ErdosAsymptotic.Colour
