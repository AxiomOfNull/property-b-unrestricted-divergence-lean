import Barrier.FrontCost

noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Real Arena
variable {n k U T R : ℕ} [NeZero (size n k)] {F E : Finset V} {r : V → ℕ}
    {s j j₀ lo hi t : ℕ} {g : ℝ}



theorem delta_one (h : Fits n k U T R) (ht : t ≤ span k U T) {v : V} (hr : r v ≤ R) :
    |trend n k U t| * r v ≤ 1 := by
  refine le_trans (mul_le_mul (radial h ht) (Nat.cast_le.mpr hr) (by positivity)
    (by unfold radius;positivity)) ?_
  have hn : (0:ℝ) < n := by exact_mod_cast h.pos
  unfold radius
  rw [div_mul_eq_mul_div,div_le_iff₀ hn,one_mul]
  have hl : 100*(U:ℝ)*R ≤ n := by exact_mod_cast h.left
  have hh : 100*(T:ℝ)*R ≤ n := by exact_mod_cast h.right
  linarith

theorem centered (h : Fits n k U T R) (ht : t ≤ span k U T)
    (hg : 0 ≤ g) (hsmall : 2*((U:ℝ)+T)*g ≤ 1)
    (hf : |velocity r F-n| ≤ g*n) :
    |trend n k U t * velocity r F - trend n k U t * n| ≤ 1 := by
  rw [← mul_sub,abs_mul]
  refine le_trans (mul_le_mul_of_nonneg_left hf (abs_nonneg _)) ?_
  rw [mul_comm g,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (trend_size h ht) hg).trans hsmall

theorem tilt_window (h : Fits n k U T R) (ht : t ≤ span k U T)
    (hg : 0 ≤ g) (hsmall : 2*((U:ℝ)+T)*g ≤ 1)
    (hf : |velocity r F-n| ≤ g*n) (he : |velocity r E-n| ≤ g*n)
    {v : V} (hr : r v ≤ R) (hc : E ∩ F = {v}) :
    trend n k U t * (velocity r (E \ F)-velocity r F) ≤ 3 := by
  have hh : velocity r (E \ F) + r v = velocity r E := by
    have h₁ := sum_sdiff (f:=fun x => (r x:ℝ)) (show E ∩ F ⊆ E from inter_subset_left)
    rw [sdiff_inter_self_left,hc,sum_singleton] at h₁
    exact h₁
  have h₁ := delta_one h ht hr
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (r v)),← abs_mul] at h₁
  rw [show velocity r (E \ F) = velocity r E - r v by linarith only [hh]]
  linarith only [(abs_le.mp (centered h ht hg hsmall hf)).1,
    (abs_le.mp (centered h ht hg hsmall he)).2,(abs_le.mp h₁).1]


theorem gap (h : Fits n k U T R) {w : ℕ} (hl : s ≤ w)
    (hu : w ≤ s + (j₀+2)*(100*k))
    (he : velocity r E ≤ 2*n) :
    (2*(w:ℝ)/size n k-2*(s:ℝ)/size n k) * velocity r (E \ F) ≤ 4*((j₀:ℝ)+2) := by
  have he' : velocity r (E \ F) ≤ velocity r E :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i _ _ => Nat.cast_nonneg _)
  have hd : 0 ≤ 2*(w:ℝ)/size n k-2*(s:ℝ)/size n k := sub_nonneg.mpr (by gcongr)
  refine (mul_le_mul_of_nonneg_left (he'.trans he) hd).trans ?_
  have ht := displacement h hu
  unfold trend at ht
  push_cast at ht
  linarith only [ht]

theorem mass_pair {v : V} (hc : E ∩ F = {v}) :
    (1/2:ℝ)^(F ∪ (E \ F)).card = 2*((1/2:ℝ)^F.card*(1/2:ℝ)^E.card) := by
  have he : F ∪ (E \ F) = F ∪ E := by ext x;simp
  have hh := card_union_add_card_inter F E
  rw [inter_comm,hc,card_singleton] at hh
  rw [he,← pow_add,← hh,pow_succ]
  ring

end Barrier.Factory
