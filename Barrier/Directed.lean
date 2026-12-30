import Barrier.Long

noncomputable section
namespace Barrier.Product
open Finset Real ErdosAsymptotic.Grid

variable {V R Y : Type} [DecidableEq V] [Fintype R] [Fintype Y]
    (π₀ : Law Y) (ν : Y → Law R) (E : Y → R → Finset V)

def size (y) := ((active (ν y)).card:ℝ)
def total (d : Y × R → R → ℝ) (z : Y × R) := ∑ i ∈ active (ν z.1), d z i
def squares (d : Y × R → R → ℝ) (z : Y × R) := ∑ i ∈ active (ν z.1), (d z i)^2
def capped (d : Y × R → R → ℝ) (b : ℝ) (z : Y × R) :=
  size ν z.1 * b * squares ν d z / (b + total ν d z)^2

/-- The precise output needed from the planted distance calculation.
All distance sums run over indexed rows in the support of the list law. -/
structure Directed (d : Y × R → R → ℝ) (n H C : ℝ) : Prop where
  uniform : ∀ y i, 0 < (ν y).p i → 1 ≤ size ν y * (ν y).p i
  outside : ∀ z, ∀ i ∈ active (ν z.1), ((E z.1 i \ anchor E z).card:ℝ) ≤ d z i
  reverse : ∀ z, ∀ i ∈ active (ν z.1),
    ((anchor E z \ E z.1 i).card:ℝ) ≤ d z i + n/H
  bound : ∀ b : ℝ, 0 < b → (π₀.joint ν).avg (capped ν d b) ≤ C*n^2

omit [Fintype Y] in
theorem cs_dist (d : Y × R → R → ℝ) (z) : total ν d z ^ 2 ≤ size ν z.1 * squares ν d z := by
  have h := sum_mul_sq_le_sq_mul_sq (active (ν z.1)) (fun _ => (1:ℝ)) (d z)
  simpa [total,size,squares] using h

omit [Fintype Y] in
theorem cap_nn (d : Y × R → R → ℝ) {b : ℝ} (hb : 0 ≤ b) (z) :
    0 ≤ capped ν d b z := by unfold capped squares size; positivity

omit [Fintype Y] in
theorem cap_high (d : Y × R → R → ℝ) {b : ℝ} (hb : 0 < b) (z) (h : b ≤ total ν d z) :
    b/4 ≤ capped ν d b z := by
  unfold capped
  have ht : 0 < total ν d z := hb.trans_le h
  rw [le_div_iff₀ (by positivity)]
  have hh : (b+total ν d z)^2 ≤ (2*total ν d z)^2 := by gcongr; linarith
  linarith only [mul_le_mul_of_nonneg_left hh hb.le,
    mul_le_mul_of_nonneg_left (cs_dist ν d z) hb.le]

def volumeCap (C c : ℝ) := 8*C/c
def squareCap (C c : ℝ) := 2*C*(1+volumeCap C c)^2/c
def areaCap (C c : ℝ) := squareCap C c + volumeCap C c

variable {π₀ ν E} {n H C c : ℝ} {d : Y × R → R → ℝ}

theorem extract_caps (h : Directed π₀ ν E d n H C) (hc : 0 < c) (hC : 0 < C)
    (hn : 0 < n) :
    ∃ bad : Y × R → Prop, prob (π₀.joint ν) bad ≤ c ∧ ∀ z, ¬bad z →
      total ν d z ≤ volumeCap C c*n^2 ∧ size ν z.1*squares ν d z ≤ squareCap C c*n^4 := by
  let T := volumeCap C c
  have ht : 0 < T := by unfold T volumeCap; positivity
  let b := T*n^2
  let u := 2*C*n^2/c
  have hb : 0 < b := by unfold b; positivity
  have hu : 0 < u := by unfold u; positivity
  let A z := capped ν d b z + capped ν d (n^2) z
  let bad z := u ≤ A z
  have h₁ (z) : capped ν d b z ≤ A z :=
    le_add_of_nonneg_right (cap_nn _ _ (by positivity) _)
  have h₂ (z) : capped ν d (n^2) z ≤ A z :=
    le_add_of_nonneg_left (cap_nn _ _ hb.le _)
  refine ⟨bad,?_,?_⟩
  · have hh (z) : u*bit (bad z) ≤ A z := by
      by_cases hz : bad z
      · rw [bit_pos hz,mul_one]; exact hz
      rw [bit_neg hz,mul_zero]
      exact (cap_nn _ _ hb.le _).trans (h₁ z)
    apply le_of_mul_le_mul_left _ hu
    rw [prob,← Law.mul]
    refine (Law.mono _ hh).trans ?_
    unfold A u
    rw [Law.add,div_mul_cancel₀ _ hc.ne']
    linarith only [h.bound b hb,h.bound (n^2) (by positivity)]
  · intro z hz
    have hz' : A z < u := lt_of_not_ge hz
    have hm : total ν d z ≤ b := by
      by_contra! hh
      have he : b/4 = u := by unfold b T u volumeCap; ring
      exact hz ((he.symm.trans_le (cap_high ν d hb z hh.le)).trans (h₁ _))
    refine ⟨hm,?_⟩
    have hm' : 0 ≤ total ν d z :=
      sum_nonneg fun i hi => le_trans (by positivity) (h.outside z i hi)
    have he := (div_le_iff₀ (by positivity : 0 < (n^2 + total ν d z)^2)).mp
      ((h₂ z).trans hz'.le)
    have h₃ := he.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add (le_refl (n^2)) hm) 2) hu.le)
    apply le_of_mul_le_mul_right _ (by positivity : 0 < n^2)
    rw [mul_right_comm]
    refine h₃.trans_eq ?_
    unfold u b T squareCap
    ring

end Barrier.Product
