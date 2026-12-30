import Asymptotic.Support
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The targets are propositions. The theorems below identify the minima,
the strict eventual bounds, and the countersequence formulation. -/
noncomputable section
namespace Barrier
open ErdosAsymptotic Finset SimpleGraph Filter

def Goal901 : Prop :=
  ∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ {V : Type} (H : Finset (Finset V)), Uniform n H →
      (H.card : ℝ) ≤ C * scale n → PropertyB H

def Goal629 : Prop :=
  ∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ {V A : Type} [Fintype V] (G : SimpleGraph V) (L : V → Finset A),
      G.IsBipartite → (∀ v, (L v).card = n) →
      (Fintype.card V : ℝ) ≤ C * scale n → ListColorable G L

def badSizes (n : ℕ) : Set ℕ :=
  {k | ∃ (V : Type) (H : Finset (Finset V)), Uniform n H ∧ ¬ PropertyB H ∧ H.card = k}

def badOrders (n : ℕ) : Set ℕ :=
  {k | ∃ (V A : Type) (_ : Fintype V) (G : SimpleGraph V) (L : V → Finset A),
    G.IsBipartite ∧ (∀ v, (L v).card = n) ∧ ¬ ListColorable G L ∧ Fintype.card V = k}

def m (n : ℕ) : ℕ := sInf (badSizes n)
def Nlist (n : ℕ) : ℕ := sInf (badOrders n)

theorem bad_nonempty (n : ℕ) : (badSizes n).Nonempty := by
  classical
  let V := Fin (2*n)
  let H := (univ : Finset V).powersetCard n
  refine ⟨H.card,V,H,fun e he => (mem_powersetCard.mp he).2,?_,rfl⟩
  rintro ⟨b,hb⟩
  have small (j : Fin 2) : (univ.filter (fun x => b x = j)).card < n := by
    by_contra! h
    obtain ⟨e,hs,he⟩ := exists_subset_card_eq h
    have hm : e ∈ H := mem_powersetCard.mpr ⟨subset_univ _,he⟩
    obtain ⟨v,hv,hh⟩ := hb e hm (j+1)
    have hz := (mem_filter.mp (hs hv)).2
    exact (show j+1 ≠ j by omega) (hh.symm.trans hz)
  have h₀ := small 0
  have h₁ := small 1
  have he : univ.filter (fun x => ¬ b x = 0) = univ.filter (fun x => b x = 1) := by
    ext x
    simp only [mem_filter,mem_univ,true_and]
    omega
  have ht := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun x => b x = 0)
  rw [he,card_univ,Fintype.card_fin] at ht
  omega

theorem double_bad {n k} (h : k ∈ badSizes n) : 2*k ∈ badOrders n := by
  classical
  obtain ⟨A,H,hu,hb,rfl⟩ := h
  let G := completeBipartiteGraph (↥H) (↥H)
  let L : (↥H ⊕ ↥H) → Finset A := Sum.elim Subtype.val Subtype.val
  refine ⟨_,A,inferInstance,G,L,IsBipartite.completeBipartiteGraph _ _,?_,?_,?_⟩
  · rintro (e | e) <;> exact hu e.val e.property
  · rintro ⟨f,hf⟩
    let b : A → Fin 2 := fun x => if ∃ e : ↥H, f (.inl e) = x then 0 else 1
    apply hb
    refine ⟨b,?_⟩
    intro e he j
    let v : ↥H := ⟨e,he⟩
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact ⟨f (.inl v),hf (.inl v),ite_eq_left ⟨v,rfl⟩⟩
    · have neg : ¬ ∃ d : ↥H, f (.inl d) = f (.inr v) := by
        rintro ⟨d,h⟩
        exact f.valid (show G.Adj (.inl d) (.inr v) from Or.inl ⟨rfl,rfl⟩) h
      exact ⟨f (.inr v),hf (.inr v),ite_eq_right neg⟩
  · simp [Fintype.card_sum,two_mul]

theorem m_attained (n) : m n ∈ badSizes n := Nat.sInf_mem (bad_nonempty n)
theorem order_attained (n) : Nlist n ∈ badOrders n :=
  Nat.sInf_mem ⟨_,double_bad (m_attained n)⟩

theorem minima (n : ℕ) : m n ≤ Nlist n ∧ Nlist n ≤ 2 * m n := by
  classical
  refine ⟨?_,Nat.sInf_le (double_bad (m_attained n))⟩
  obtain ⟨V,A,inst,G,L,hg,hu,hb,hv⟩ := order_attained n
  have h : (univ.image L).card ∈ badSizes n := by
    refine ⟨A,univ.image L,?_,fun hp => hb (listColorable_of_propertyB hg L hp),rfl⟩
    intro e he
    obtain ⟨x,_,rfl⟩ := mem_image.mp he
    exact hu x
  exact (Nat.sInf_le h).trans (card_image_le.trans_eq (card_univ.trans hv))

def Diverges (g : ℕ → ℕ) := Tendsto (fun n => (g n : ℝ) / scale n) atTop atTop

theorem divergence_iff (g : ℕ → ℕ) : Diverges g ↔
    ∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n ≥ N, C * scale n < (g n : ℝ) := by
  have hs (n : ℕ) (hn : 1 ≤ n) : 0 < scale n := by
    have hn' : 0 < n := hn
    unfold scale
    positivity
  unfold Diverges
  rw [tendsto_atTop]
  constructor
  · intro h C hc
    obtain ⟨N,hN⟩ := eventually_atTop.1 (h (C+1))
    refine ⟨max 1 N,fun n hn => ?_⟩
    rw [← lt_div_iff₀ (hs n (le_trans (le_max_left _ _) hn))]
    exact lt_of_lt_of_le (by linarith : C < C + 1) (hN n ((le_max_right _ _).trans hn))
  · intro h C
    obtain ⟨N,hN⟩ := h (max C 1) (by positivity)
    refine eventually_atTop.2 ⟨max 1 N, fun n hn => ?_⟩
    refine (le_max_left C 1).trans (le_div_iff₀ (hs n ((le_max_left _ _).trans hn)) |>.mpr ?_)
    exact (hN n ((le_max_right _ _).trans hn)).le

theorem semantic901 : Goal901 ↔ Diverges m := by
  rw [divergence_iff]
  constructor
  · intro h C hc
    obtain ⟨N,hN⟩ := h C hc
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨V,H,hu,hb,he⟩ := m_attained n
    rw [← he]
    exact lt_of_not_ge fun hle => hb (hN n hn H hu hle)
  · intro h C hc
    obtain ⟨N,hN⟩ := h C hc
    refine ⟨N,?_⟩
    intro n hn V H hu hle
    by_contra hb
    have he : m n ≤ H.card := Nat.sInf_le (show H.card ∈ badSizes n from ⟨V,H,hu,hb,rfl⟩)
    exact (hN n hn).not_ge ((Nat.cast_le.mpr he).trans hle)

theorem semantic629 : Goal629 ↔ Diverges Nlist := by
  rw [divergence_iff]
  constructor
  · intro h C hc
    obtain ⟨N,hN⟩ := h C hc
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨V,A,inst,G,L,hg,hu,hb,he⟩ := order_attained n
    rw [← he]
    exact lt_of_not_ge fun hle => hb (hN n hn G L hg hu hle)
  · intro h C hc
    obtain ⟨N,hN⟩ := h C hc
    refine ⟨N,?_⟩
    intro n hn V A inst G L hg hu hle
    by_contra hb
    have he : Nlist n ≤ Fintype.card V := Nat.sInf_le
      (show Fintype.card V ∈ badOrders n from ⟨V,A,inst,G,L,hg,hu,hb,rfl⟩)
    exact (hN n hn).not_ge ((Nat.cast_le.mpr he).trans hle)

theorem goals_equivalent : Goal901 ↔ Goal629 := by
  rw [semantic901,semantic629,divergence_iff,divergence_iff]
  constructor
  · intro h C hc
    obtain ⟨N,hN⟩ := h C hc
    exact ⟨N,fun n hn => (hN n hn).trans_le (Nat.cast_le.mpr (minima n).1)⟩
  · intro h C hc
    obtain ⟨N,hN⟩ := h (2*C) (by positivity)
    refine ⟨N,fun n hn => ?_⟩
    have hh : (Nlist n : ℝ) ≤ 2*(m n : ℝ) := by exact_mod_cast (minima n).2
    linarith only [hh,hN n hn]

def CofinalFailure : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∃ n ≥ N,
    ∃ (V : Type) (_ : Fintype V) (H : Finset (Finset V)),
      Uniform n H ∧ ¬PropertyB H ∧ (H.card : ℝ) < C * scale n

theorem counterexamples : ¬ Goal901 ↔ CofinalFailure := by
  classical
  constructor
  · intro h
    unfold Goal901 at h
    push Not at h
    obtain ⟨C,hc,h⟩ := h
    refine ⟨C+1,by linarith,fun N => ?_⟩
    obtain ⟨n,hn,V,H,hu,hle,hb⟩ := h (max N 1)
    have hn' : 0 < n := (le_max_right _ _).trans hn
    have hs : 0 < scale n := by unfold scale; positivity
    have hf : ¬Bound901 (C+1) n := fun hh => by linarith [hh H hu hb]
    rw [bound901_iff_finite] at hf
    push Not at hf
    exact ⟨n,(le_max_left _ _).trans hn,hf⟩
  · rintro ⟨C,hc,h⟩ hg
    obtain ⟨N,hN⟩ := hg C hc
    obtain ⟨n,hn,V,_,H,hu,hb,hle⟩ := h N
    exact hb (hN n hn H hu hle.le)

end Barrier
