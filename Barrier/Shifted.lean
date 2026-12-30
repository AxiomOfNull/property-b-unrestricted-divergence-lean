import Barrier.SplitRate

noncomputable section
namespace Barrier.ShortCut
open Finset ErdosAsymptotic.Grid Real Plant
open scoped Classical
variable {V I C : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Rows Factory Restrict
variable (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R l : ℕ} [NeZero (size n k)] {a A η X B g : ℝ}


variable (h : Fits n k U T R) (hA : 0 < A) (hs : Pruned q S A n η X B g)
    (hc : ∀ b, ∀ i ∈ rows b, S.live b i) (hg : 0 ≤ g) (hsmall : 2*((U:ℝ)+T)*g ≤ 1)
    (hf : ∀ b, ∀ i ∈ rows b, |velocity (speed S.fresh R) (S.edge i)-n| ≤ g*n)
    (hgrid : 2*(∑ v, speed S.fresh R v) ≤ k)
    (ha : 0 < a) (hl : 0 < l)
include h hA hs hc hg hsmall hf ha
include hgrid

theorem choose_shifted (ht : 2 ≤ a*n) (hl : 0 < l) {b m : ℕ}
    (hb : 0 < b) (h₁ : b < U) (h₂ : b+m ≤ T)
    (hw : 4*(factor a B * scaleCost A l) ≤ (b:ℝ)*l*a) :
    ∃ i < 100*k*b, pr (pack S rows true n k U T R l (idx (cut k U + m*(100*k)) true i - 1) a) +
      pr (pack S rows false n k U T R l (idx (cut k U + m*(100*k)) false i - 1) a) ≤ 1/4 := by
  have hn := h.pos
  have hk := h.fine
  have hp : 0 < 100*k := by positivity
  have h₁' : 100*k*b < cut k U + m*(100*k) :=
    (Nat.mul_lt_mul_of_pos_left h₁ hp).trans_le (Nat.le_add_right _ _)
  have h₂' : cut k U + m*(100*k) + 100*k*b ≤ span k U T := by
    unfold cut span
    have hh := Nat.mul_le_mul_left (100*k) h₂
    rw [Nat.mul_add] at hh ⊢
    rw [Nat.mul_comm m];omega
  have hz : 0 < vol n k l * (a/3) := by unfold vol size;positivity
  refine choose_index (fun c t => pr (pack S rows c n k U T R l t a)) (fun _ _ => pr_nn _)
    h₁' h₂' (by positivity) hz (H:=factor a B * scaleCost A l) ?_ ?_
  · intro c
    simp_rw [mul_assoc (vol n k l)]
    exact pack_grid S q rows c h hA hs hc hg hsmall hf hgrid ha ht l
  calc
    _ ≤ (b:ℝ)*l*a/2 := by linarith only [hw]
    _ = _ := by unfold vol size;push_cast;field_simp <;> ring

end Barrier.ShortCut
