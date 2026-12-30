module
public import Asymptotic.Comparison
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum

@[expose] public section
noncomputable section

namespace ErdosAsymptotic.Late
open Grid Finset

def tick {m : ℕ} (w : Fin m) := w.val + 1

theorem tick_cdf (m d : ℕ) :
    E (fun w : Fin m => bit (tick w ≤ d)) = ((min d m : ℕ) : ℝ) / m := by
  let S := univ.filter (fun w : Fin m => tick w ≤ d)
  have him : S.image Fin.val = range (min d m) := by
    ext i
    rw [mem_image, mem_range]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw' := (mem_filter.mp hw).2
      unfold tick at hw'
      omega
    · intro hi
      exact ⟨⟨i, by omega⟩, mem_filter.mpr ⟨mem_univ _, show i+1 ≤ d by omega⟩, rfl⟩
  have hs : S.card = min d m := by
    rw [← card_image_of_injective S Fin.val_injective, him, card_range]
  have hsum : (∑ w : Fin m, bit (tick w ≤ d)) = ∑ _w ∈ S, (1:ℝ) := by
    unfold S
    rw [sum_filter]
    exact sum_congr rfl (fun w _ => by by_cases h : tick w ≤ d <;> simp [bit,h])
  rw [E, hsum, sum_const, nsmul_eq_mul, mul_one, hs, Fintype.card_fin]

theorem tick_cap {m step : ℕ} (h : step ≤ m) (l : ℕ) :
    E (fun w : Fin m => bit (tick w ≤ 80 * step * l)) ≤
      80 * E (fun w : Fin m => bit (tick w ≤ step)) * l := by
  rw [tick_cdf, tick_cdf, min_eq_left h]
  refine le_trans (div_le_div_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (min_le_left (80 * step * l) m)) (by positivity)) ?_
  push_cast
  exact le_of_eq (by ring)

variable {α β Ω : Type*}

def reveal (t : α → β ⊕ Ω) : α → Option β := fun x => (t x).elim some (fun _ => none)

abbrev Live (h : α → Option β) := {x // h x = none}

def fill (h : α → Option β) (z : Live h → Ω) : α → β ⊕ Ω :=
  fun x => match hv : h x with
    | none => Sum.inr (z ⟨x,hv⟩)
    | some b => Sum.inl b

@[simp] theorem reveal_fill (h : α → Option β) (z : Live h → Ω) :
    reveal (fill h z) = h := by
  funext x
  unfold reveal fill
  split <;> simp_all

theorem fill_live (h : α → Option β) (z : Live h → Ω) (x : Live h) :
    fill h z x.val = Sum.inr (z x) := by
  have hx := x.property
  unfold fill
  split <;> simp_all

def exposureEquiv : (Σ h : α → Option β, Live h → Ω) ≃ (α → β ⊕ Ω) := by
  refine Equiv.ofBijective (fun p => fill p.1 p.2) ⟨?_, ?_⟩
  · rintro ⟨h,z⟩ ⟨g,y⟩ (he : fill h z = fill g y)
    have eh := congrArg reveal he
    rw [reveal_fill, reveal_fill] at eh
    subst g
    have : z = y := by
      funext x
      apply Sum.inr.inj (α := β)
      rw [← fill_live, ← fill_live, he]
    rw [this]
  · intro t
    have hw (x : Live (reveal t)) : ∃ w, t x.val = Sum.inr w := by
      have hx := x.property
      cases ht : t x.val <;> simp_all [reveal]
    choose z hz using hw
    refine ⟨⟨reveal t,z⟩, ?_⟩
    change fill (reveal t) z = t
    funext x
    cases ht : t x with
    | inl b =>
      have hx : reveal t x = some b := by simp [reveal,ht]
      unfold fill
      split <;> simp_all
    | inr w =>
      let X : Live (reveal t) := ⟨x,by simp [reveal,ht]⟩
      exact (fill_live _ z X).trans ((hz X).symm.trans ht)

variable [Fintype α] [DecidableEq α] [Fintype β]

theorem exposure_sum [Fintype Ω] (f : (α → β ⊕ Ω) → ℝ) :
    (∑ t, f t) = ∑ h : α → Option β, ∑ z : Live h → Ω, f (fill h z) := by
  rw [← Equiv.sum_comp (exposureEquiv (α := α) (β := β) (Ω := Ω)) f,
      Fintype.sum_sigma]
  rfl

/-- A comparison after conditioning on a random early history. Both the candidate
sets and feasibility of the early slots may depend on the whole history.
A late certificate can depend on all remaining ranks. -/
theorem exposed_compare {ι : Type*} [Fintype ι] (small : Fintype.card ι ≤ 3)
    {m step : ℕ} [NeZero m] (hs : step ≤ m)
    (P Q : (α → β ⊕ Fin m) → Prop)
    (cover : ∀ h : α → Option β, (∃ z, P (fill h z)) →
      ∃ Z : ι → Finset (Live h), (∀ z, P (fill h z) → Adaptive Z tick step z) ∧
        (∀ z, Short Z tick step z → Q (fill h z))) :
    E (fun t => bit (P t)) ≤ 4800 ^ Fintype.card ι * E (fun t => bit (Q t)) := by
  classical
  unfold E
  rw [← mul_div_assoc, exposure_sum, exposure_sum (fun t => bit (Q t)), mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun h _ => ?_
  by_cases he : ∃ z, P (fill h z)
  · obtain ⟨Z, hp, hq⟩ := cover h he
    have h₁ : E (fun z => bit (P (fill h z))) ≤
        E (fun z : Live h → Fin m => bit (Adaptive Z tick step z)) := by
      apply E_mono
      intro z
      by_cases ht : P (fill h z)
      · rw [bit_pos ht, bit_pos (hp z ht)]
      · rw [bit_neg ht]; exact bit_nn _
    have h₂ : E (fun z : Live h → Fin m => bit (Short Z tick step z)) ≤
        E (fun z => bit (Q (fill h z))) := by
      apply E_mono
      intro z
      by_cases ht : Short Z tick step z
      · rw [bit_pos ht, bit_pos (hq z ht)]
      · rw [bit_neg ht]; exact bit_nn _
    have h₃ := h₁.trans ((adaptive_compare small Z tick step (tick_cap hs)).trans
      (mul_le_mul_of_nonneg_left h₂ (by positivity)))
    unfold E at h₃
    rw [← mul_div_assoc] at h₃
    exact (div_le_div_iff_of_pos_right (by positivity)).mp h₃
  · have hz (z : Live h → Fin m) : bit (P (fill h z)) = 0 := bit_neg fun hw => he ⟨z,hw⟩
    simp_rw [hz, sum_const_zero]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => bit_nn _)

end ErdosAsymptotic.Late
