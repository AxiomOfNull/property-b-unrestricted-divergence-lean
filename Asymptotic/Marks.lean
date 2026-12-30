module
public import Asymptotic.Exposure
public import Asymptotic.Split

@[expose] public section
noncomputable section
namespace ErdosAsymptotic.Grid
open Finset Function Late

variable {α Ω β : Type*}

theorem E_equiv [Fintype Ω] [Fintype β] (e : Ω ≃ β) (F : β → ℝ) :
    E (fun x => F (e x)) = E F := by
  unfold E
  rw [Equiv.sum_comp, Fintype.card_congr e]

theorem E_pair [Fintype Ω] [Fintype β] (F : Ω × β → ℝ) :
    E F = E (fun x => E fun y => F (x,y)) := by
  unfold E
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv_rev,← sum_mul]
  ring

theorem E_left [Fintype Ω] (a : ℝ) (f : Ω → ℝ) :
    E (fun t => a * f t) = a * E f := by unfold E; rw [← mul_sum,mul_div_assoc]

theorem E_right [Fintype Ω] (a : ℝ) (f : Ω → ℝ) :
    E (fun t => f t * a) = E f * a := by unfold E; rw [← sum_mul,div_mul_eq_mul_div]

theorem E_add [Fintype Ω] (f g : Ω → ℝ) :
    E (fun t => f t + g t) = E f + E g := by unfold E; rw [sum_add_distrib,add_div]

variable [Fintype α] [DecidableEq α] [Fintype Ω] [Nonempty Ω]

/-- Refresh one coordinate of a uniform sample by an involution. -/
theorem refresh (x : α) (f : (α → Ω) → ℝ) :
    E (fun t => E fun w => f (update t x w)) = E f := by
  let sw := fun z : (α → Ω) × Ω => (update z.1 x z.2,z.1 x)
  have hi : Involutive sw := by intro z; simp [sw]
  have h := E_equiv (Equiv.mk sw sw hi hi) (fun z => f z.1)
  rw [E_pair,E_pair (fun z : (α → Ω) × Ω => f z.1)] at h
  simp only [E_const] at h
  exact h

variable [LinearOrder Ω]

omit [Nonempty Ω] in
theorem opposite_one' (f g : Ω → ℝ) (hf : Antitone f) (hg : Monotone g)
    [Nonempty Ω] : E (fun x => f x * g x) ≤ E f * E g := by
  have h (x y : Ω) : f x*g x + f y*g y ≤ f x*g y + f y*g x := by
    rcases le_total x y with h|h
    · nlinarith [mul_nonneg (sub_nonneg.mpr (hf h)) (sub_nonneg.mpr (hg h))]
    · nlinarith [mul_nonneg (sub_nonneg.mpr (hf h)) (sub_nonneg.mpr (hg h))]
  have hh : E (fun x => f x*g x + E (fun y => f y*g y)) ≤
      E (fun x => f x*E g + E f*g x) := by
    apply E_mono
    intro x
    have H := E_mono (fun y => h x y)
    rwa [E_add, E_const, E_add, E_left, E_right] at H
  rw [E_add,E_const,E_add,E_right,E_left] at hh
  linarith

theorem opposite_real (f g : (α → Ω) → ℝ) (hf : Antitone f) (hg : Monotone g) :
    E (fun t => f t * g t) ≤ E f * E g := by
  suffices aux : ∀ S : Finset α, (∀ t u : α → Ω, (∀ i ∈ S, t i = u i) →
      f t = f u ∧ g t = g u) → E (fun t => f t * g t) ≤ E f * E g by
    exact aux univ fun t u he => by rw [funext fun i => he i (mem_univ i)]; exact ⟨rfl,rfl⟩
  intro S
  induction S using Finset.induction_on generalizing f g with
  | empty =>
    intro h
    let z : α → Ω := fun _ => Classical.arbitrary Ω
    have hc (t) := h t z (by simp)
    have a : f = fun _ => f z := funext fun t => (hc t).1
    have b : g = fun _ => g z := funext fun t => (hc t).2
    rw [a,b,E_const,E_const,E_const]
  | @insert x S hx ih =>
    intro h
    let F := fun t => E fun w => f (update t x w)
    let G := fun t => E fun w => g (update t x w)
    have hu {t u : α → Ω} {w v : Ω} (ht : t ≤ u) (hw : w ≤ v) :
        update t x w ≤ update u x v := by
      intro i
      by_cases hi : i = x
      · simpa [hi] using hw
      · simpa [hi] using ht i
    have hF : Antitone F := fun _ _ htu => E_mono fun _ => hf (hu htu le_rfl)
    have hG : Monotone G := fun _ _ htu => E_mono fun _ => hg (hu htu le_rfl)
    have hI : E (fun t => F t * G t) ≤ E F * E G := by
      apply ih F G hF hG
      intro t u he
      have heq (w : Ω) := h (update t x w) (update u x w) (by
        intro i hi
        rcases mem_insert.mp hi with rfl|hi
        · simp
        · have hn : i ≠ x := fun hix => hx (hix ▸ hi)
          simpa [hn] using he i hi)
      exact ⟨congrArg E (funext fun w => (heq w).1),congrArg E (funext fun w => (heq w).2)⟩
    unfold F G at hI
    rw [refresh,refresh] at hI
    rw [← refresh x (fun t => f t * g t)]
    exact le_trans (E_mono fun t => opposite_one' _ _
      (fun _ _ h => hf (hu (le_refl t) h)) (fun _ _ h => hg (hu (le_refl t) h))) hI

theorem bit_and (p q : Prop) : bit (p ∧ q) = bit p * bit q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [bit,hp,hq]

theorem bit_le {p q : Prop} (hp : p → q) : bit p ≤ bit q := by
  by_cases h : p
  · rw [bit_pos h,bit_pos (hp h)]
  · rw [bit_neg h]; exact bit_nn _

theorem opposite (P Q : (α → Ω) → Prop) (hp : Antitone P) (hq : Monotone Q) :
    E (fun t => bit (P t ∧ Q t)) ≤ E (fun t => bit (P t)) * E (fun t => bit (Q t)) := by
  simp_rw [bit_and]
  exact opposite_real _ _ (fun _ _ h => bit_le (hp h)) (fun _ _ h => bit_le (hq h))

theorem all_by {w : ℕ} [NeZero w] (S : Finset α) (d : ℕ) (hd : d ≤ w) :
    E (fun t : α → Fin w => bit (∀ x ∈ S, tick (t x) ≤ d)) = ((d:ℝ)/w)^S.card := by
  simp_rw [bit_all]
  have h := independent_blocks ({()} : Finset Unit) (fun _ => S)
    (by intro i j h; exact (h (Subsingleton.elim i j)).elim) (fun _ (z : Fin w) => bit (tick z ≤ d))
  simpa only [prod_singleton,tick_cdf,min_eq_left hd] using h

end ErdosAsymptotic.Grid
