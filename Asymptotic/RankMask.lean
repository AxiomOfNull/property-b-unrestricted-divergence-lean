module
public import Asymptotic.Exposure
public import Asymptotic.Prefix
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ErdosAsymptotic.Grid
open Finset Prefix Late

variable {α : Type*} [DecidableEq α] [Fintype α] {w l : ℕ}

abbrev Outside (S : Finset α) := {x : α // x ∉ S}

def prefixSet (w : ℕ) {n : ℕ} (t : α → Fin n) : Finset α :=
  univ.filter fun x => tick (t x) ≤ w

def merge (S : Finset α) (a : S → Fin w) (b : Outside S → Fin l) (x : α) : Fin (w+l) :=
  if h : x ∈ S then Fin.castAdd l (a ⟨x,h⟩) else Fin.natAdd w (b ⟨x,h⟩)

theorem prefix_merge (S : Finset α) (a : S → Fin w) (b : Outside S → Fin l) :
    prefixSet w (merge S a b) = S := by
  ext x
  by_cases h : x ∈ S <;> simp [prefixSet,tick,merge,h]

def maskEquiv (α : Type*) [Fintype α] [DecidableEq α] (w l : ℕ) :
    (Σ S : Finset α, (S → Fin w) × (Outside S → Fin l)) ≃ (α → Fin (w+l)) := by
  refine Equiv.ofBijective (fun p => merge p.1 p.2.1 p.2.2) ⟨?_,?_⟩
  · rintro ⟨S,a,b⟩ ⟨T,c,d⟩ (he : merge S a b = merge T c d)
    have hh := congrArg (prefixSet w) he
    rw [prefix_merge,prefix_merge] at hh
    subst T
    have ha : a = c := by
      funext x
      apply Fin.ext
      have h := congrArg Fin.val (congrFun he x.val)
      simpa [merge,x.property] using h
    have hb : b = d := by
      funext x
      apply Fin.ext
      have h := congrArg Fin.val (congrFun he x.val)
      simpa [merge,x.property] using h
    rw [ha,hb]
  · intro t
    let S := prefixSet w t
    have hS (x : α) : x ∈ S ↔ (t x).val < w := by simp [S,prefixSet,tick]
    let a : S → Fin w := fun x => ⟨(t x).val,(hS _).mp x.property⟩
    let b : Outside S → Fin l := fun x => ⟨(t x).val - w, by
      have := mt (hS x.val).mpr x.property
      omega⟩
    refine ⟨⟨S,a,b⟩,?_⟩
    change merge S a b = t
    funext x
    apply Fin.ext
    unfold merge
    split
    · rfl
    · rename_i hn
      have := mt (hS x).mpr hn
      simp only [b,Fin.val_natAdd]
      omega

theorem mask_law [NeZero w] [NeZero l] (F : (α → Fin (w+l)) → ℝ) :
    E F = avg ((w : ℝ)/(w+l)) univ (fun S =>
      E fun a : S → Fin w => E fun b : Outside S → Fin l => F (merge S a b)) := by
  unfold E avg
  rw [powerset_univ, ← Equiv.sum_comp (maskEquiv α w l) F, Fintype.sum_sigma,
    div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun S _ => ?_
  rw [Fintype.sum_prod_type]
  change (∑ a : S → Fin w, ∑ b : Outside S → Fin l, F (merge S a b)) * _ = _
  have hw : (0:ℝ) < w := Nat.cast_pos.mpr (NeZero.pos w)
  have hl : (0:ℝ) < l := Nat.cast_pos.mpr (NeZero.pos l)
  have hfrac : 1-(w : ℝ)/(w+l) = (l : ℝ)/(w+l) := by field_simp; ring
  have hcard : Fintype.card (Outside S) = Fintype.card α - S.card := by
    unfold Outside
    rw [Fintype.card_subtype_compl (fun x => x ∈ S), Fintype.card_coe]
  simp only [weight, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hcard,
    card_univ, Nat.cast_pow, Nat.cast_add, hfrac, div_pow]
  simp only [div_eq_mul_inv, ← sum_mul]
  have hN : ((w : ℝ)+l)^Fintype.card α =
      ((w : ℝ)+l)^S.card * ((w : ℝ)+l)^(Fintype.card α - S.card) := by
    rw [← pow_add,Nat.add_sub_of_le (card_le_univ S)]
  rw [hN]
  field_simp

/-- Events reading only the prefix and its original ranks use ordinary
independent marks, even on a subsequently planted tail. -/
def mark {n : ℕ} (w : ℕ) (t : α → Fin n) (x : prefixSet w t) : Fin w :=
  ⟨(t x.val).val, (mem_filter.mp x.property).2⟩

theorem ordinary_law (w l : ℕ) [NeZero w] [NeZero l]
    (F : (S : Finset α) → (S → Fin w) → ℝ) :
    E (fun t : α → Fin (w+l) => F (prefixSet w t) (mark w t)) =
      avg ((w:ℝ)/(w+l)) univ (fun S => E (F S)) := by
  have he (S : Finset α) (a : S → Fin w) (b : Outside S → Fin l) :
      F (prefixSet w (merge S a b)) (mark w (merge S a b)) = F S a := by
    have h : ∀ T : Finset α, ∀ z : T → Fin w, T = S →
        (∀ x : T, (z x).val = (merge S a b x.val).val) → F T z = F S a := by
      rintro T z rfl hz
      have : z = a := by
        funext x
        apply Fin.ext
        simpa [merge,x.property] using hz x
      rw [this]
    exact h _ _ (prefix_merge S a b) (fun _ => rfl)
  rw [mask_law]
  simp_rw [he,E_const]

end ErdosAsymptotic.Grid
