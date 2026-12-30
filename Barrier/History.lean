import Asymptotic.Uniform
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Finite prefix histories. All selection can inspect the entire outcome.
We use unnormalized fibers, so no denominator at a null history is required. -/
noncomputable section
namespace Barrier
open Finset ErdosAsymptotic.Grid
variable {Ω X H : Type*} [Fintype Ω]

def pr (A : Ω → Prop) := E (fun x => bit (A x))

theorem pr_nn (A : Ω → Prop) : 0 ≤ pr A := E_nn (fun _ => bit_nn _)

theorem pr_mono {A B : Ω → Prop} (h : ∀ x, A x → B x) : pr A ≤ pr B := by
  apply E_mono
  intro x
  by_cases ha : A x
  · rw [bit_pos ha, bit_pos (h x ha)]
  · rw [bit_neg ha]
    exact bit_nn _

theorem pr_congr {A B : Ω → Prop} (h : ∀ x, A x ↔ B x) : pr A = pr B :=
  le_antisymm (pr_mono fun x => (h x).mp) (pr_mono fun x => (h x).mpr)

theorem pr_split (A B : Ω → Prop) :
    pr (fun x => A x ∧ B x) + pr (fun x => A x ∧ ¬ B x) = pr A := by
  have hh (x : Ω) : bit (A x ∧ ¬ B x) = bit (A x) - bit (A x ∧ B x) := by
    by_cases ha : A x <;> by_cases hb : B x <;> simp [bit,ha,hb]
  unfold pr
  simp_rw [hh]
  rw [E_sub]
  ring

theorem fiber_sum (key : Ω → X) [DecidableEq X] (A : Ω → Prop) :
    ∑ v ∈ univ.image key, pr (fun y => key y = v ∧ A y) = pr A := by
  unfold pr
  rw [← E_sum (univ.image key) (fun y v => bit (key y = v ∧ A y))]
  congr 1
  ext y
  rw [sum_eq_single_of_mem (key y) (mem_image_of_mem key (mem_univ y))]
  · simp
  · intro b _ hb
    exact bit_neg fun h => hb h.1.symm

/-- It is enough to check on fibers at outcomes where A holds. -/
theorem by_fiber (key : Ω → X) (A B : Ω → Prop) (c d : ℝ) (hd : 0 ≤ d)
    (h : ∀ x, A x →
      c * pr (fun y => key y = key x ∧ A y) ≤
      d * pr (fun y => key y = key x ∧ B y)) :
    c * pr A ≤ d * pr B := by
  classical
  rw [← fiber_sum key A, ← fiber_sum key B, mul_sum, mul_sum]
  refine sum_le_sum fun b _ => ?_
  by_cases hb : ∃ x, key x = b ∧ A x
  · obtain ⟨x,he,ha⟩ := hb
    rw [← he]
    exact h x ha
  · have he (y : Ω) : bit (key y = b ∧ A y) = 0 := bit_neg fun hy => hb ⟨y,hy⟩
    have hz : pr (fun y => key y = b ∧ A y) = 0 := by simp [pr,he,E]
    rw [hz,mul_zero]
    exact mul_nonneg hd (pr_nn _)

def High (key : Ω → H) (B : Ω → Prop) (τ : ℝ) (x : Ω) : Prop :=
  τ * pr (fun y => key y = key x) < pr (fun y => key y = key x ∧ B y)

def Nested (key : ℕ → Ω → H) :=
  ∀ {i j : ℕ}, i ≤ j → ∀ {x y}, key j x = key j y → key i x = key i y

/-- A single exceptional-event budget for every retrospective time selection,
including selections made with knowledge of the future. -/
theorem maximal (key : ℕ → Ω → H) (href : Nested key)
    (B : Ω → Prop) (τ : ℝ) (ht : 0 ≤ τ) :
    τ * pr (fun x => ∃ i, High (key i) B τ x) ≤ pr B := by
  classical
  let hit := fun x => ∃ i, High (key i) B τ x
  let first (x : Ω) := if h : hit x then Nat.find h else 0
  let code (x : Ω) := (first x, key (first x) x)
  have chosen (x) (hx : hit x) : High (key (first x)) B τ x := by
    dsimp [first]
    rw [dite_eq_left hx]
    exact Nat.find_spec hx
  have earliest (x) (i) (hi : High (key i) B τ x) : first x ≤ i := by
    have hx : hit x := ⟨i,hi⟩
    dsimp [first]
    rw [dite_eq_left hx]
    exact Nat.find_min' hx hi
  have he (x y : Ω) (hx : hit x) (h : key (first x) y = key (first x) x) :
      code y = code x := by
    have hs := chosen x hx
    have hy : High (key (first x)) B τ y := by unfold High at *; rw [h]; exact hs
    have hle := earliest y _ hy
    have hh := chosen y ⟨_,hy⟩
    have hh' : High (key (first y)) B τ x := by
      unfold High at hh ⊢
      rw [href hle h] at hh
      exact hh
    have eq := le_antisymm hle (earliest x _ hh')
    unfold code
    rw [eq,h]
  refine le_trans (by_fiber code hit B τ 1 zero_le_one ?_) (one_mul _).le
  intro x hx
  rw [one_mul]
  refine (mul_le_mul_of_nonneg_left (pr_mono ?_) ht).trans
    ((chosen x hx).le.trans (pr_mono ?_))
  · intro y hy
    have hc := hy.1
    unfold code at hc
    obtain ⟨h1,h2⟩ := Prod.mk.inj hc
    rw [h1] at h2
    exact h2
  · exact fun y hy => ⟨he x y hx hy.1,hy.2⟩

end Barrier
