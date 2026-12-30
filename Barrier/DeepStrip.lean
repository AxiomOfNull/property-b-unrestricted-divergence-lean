import Barrier.CoverCost

noncomputable section
namespace Barrier.Deep
open Rows Factory Finset ErdosAsymptotic.Grid Real Restrict ShortCut
open scoped Classical

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
    (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R t u w : ℕ} [NeZero (size n k)] {a A η X B g : ℝ}

theorem strip_clock (h : Fits n k U T R) (hw : w ≤ span k U T) (ht : t ≤ w+u*(100*k))
    (v : V) :
    let M := run n k U R S (rows c) (span k U T) 0
    pr (stripP M v w t) ≤ (u:ℝ)/n * speed S.fresh R v := by
  intro M
  let r := speed S.fresh R v
  let b := Factory.base n k U r
  let D := size n k
  have h₀ := window S (rows c) (span k U T) 0 h
  have hp : 0 < r := speed_pos _ h.nonzero _
  have hb : b+r*w ≤ D := by
    have hh : 3*(b+r*span k U T) ≤ 2*D := h₀.upper v
    have := Nat.mul_le_mul_left r hw
    omega
  have hn := h.pos
  have hk := h.fine
  have he : stripP M v w t = (fun x => (fun z => w < M.time v z ∧ M.time v z ≤ t) (x v)) := rfl
  rw [he,one_pr v (fun z => w < M.time v z ∧ M.time v z ≤ t)]
  refine le_trans (pr_mono (B:=@Clock.segment D b r w (u*(100*k)))
    (fun x hx => ⟨hx.1,hx.2.trans ht⟩)) ?_
  rw [Clock.mass hp hb]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _))
    (Nat.cast_nonneg _)).trans_eq ?_
  unfold D size r;push_cast;field_simp

omit [NeZero (size n k)] in
theorem shift_eq (h : Fits n k U T R) (hw : t = w+u*(100*k)) :
    trend n k U t*n = trend n k U w*n + 2*(u:ℝ) := by
  have hk := h.fine
  have hn := h.pos
  subst t
  unfold trend size;push_cast;field_simp;ring

end Barrier.Deep
