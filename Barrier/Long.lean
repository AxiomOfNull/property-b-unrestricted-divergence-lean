import Barrier.Balance

noncomputable section
namespace Barrier.Product
open Finset Real ErdosAsymptotic.Grid Series

def degreeCap (a K c T : ℝ) := T * (K/a) / c^2
def lengthCap (a K c T T' D₀ : ℝ) :=
  1 + degreeCap a K c T * D₀ * T' * Matrix.momentCap (a/3) K 2 / c^2

theorem length_ge {a K c T T' D₀ : ℝ} (ha : 0 < a) (hK : 0 < K)
    (hT : 0 < T) (hT' : 0 < T') (hD : 0 < D₀) :
    1 ≤ lengthCap a K c T T' D₀ := by
  unfold lengthCap degreeCap Matrix.momentCap
  exact le_add_of_nonneg_right (by positivity)

variable {V R Y : Type} [Fintype V] [DecidableEq V] [Fintype R] [Fintype Y]
  (π₀ : Law Y) (ν : Y → Law R) (E : Y → R → Finset V)
  (σ : Law (Finset V)) (P : Y → Finset V → Prop)

def anchorControl (bad : Y × R → Prop) (n H T T' : ℝ) :=
  ∀ z, ¬smallList ν H n z.1 → ¬bad z →
    volume (ν z.1) (E z.1) (anchor E z) ≤ T*n^2 ∧
    rectangle (ν z.1) (E z.1) (anchor E z) ≤ T'*n^3/H

theorem short_mass {a K c T T' D₀ n D H : ℝ}
    (ha : 0 < a) (hK : 0 < K) (hc : 0 < c)
    (hT : 0 < T) (hT' : 0 < T') (hD₀ : 0 < D₀)
    (hn : 0 < n) (hn' : K/a ≤ c*n) (hD : 1 ≤ D)
    (hH : H = lengthCap a K c T T' D₀ * (1+D))
    (hσ : SelfBound σ id a K) (hJ : SelfBound (π₀.joint ν) (anchor E) a K)
    (hv : ∀ v, Array.marginal (π₀.joint ν) (anchor E) v ≤ D₀*D/n)
    (hs : ∀ y s, P y s → (s.card:ℝ) ≤ n)
    (bad : Y × R → Prop) (hb : prob (π₀.joint ν) bad ≤ c)
    (hctrl : anchorControl ν E bad n H T T')
    (hz : onEvent π₀ σ P (fun y s => 1-rate (ν y) (E y) s) ≤ c)
    (hgood : 7*c*n ≤ onEvent π₀ σ P (fun y => yieldCount (ν y) (E y))) :
    2*c*n ≤ onEvent π₀ σ (fun y s => P y s ∧ smallList ν H n y)
      (fun y => yieldCount (ν y) (E y)) := by
  classical
  let L := degreeCap a K c T
  let U := Matrix.momentCap (a/3) K 2
  have hL : 0 < L := by unfold L degreeCap; positivity
  have hU : 0 < U := by unfold U Matrix.momentCap; positivity
  have hd : 0 < D := by linarith
  have hh : 0 < H := by rw [hH]; unfold lengthCap; change 0 < (1+L*D₀*T'*U/c^2)*(1+D); positivity
  let G (z : Y × R) := ¬smallList ν H n z.1 ∧ ¬bad z
  let F (z : Y × R) := if G z then frequent (ν z.1) (E z.1) (anchor E z) L else ∅
  let W (z : Y × R) := if G z then boxCount (ν z.1) (E z.1) (anchor E z) L else fun _ => 0
  have hw (z u) : 0 ≤ W z u := by unfold W; split; exact box_nn _ _ _ _ _; exact le_rfl
  let ω := π₀.joint ν
  have hacc := account π₀ ν E σ P H n hn L bad F W hw (fun z h₁ h₂ => by
    simp [F,W,G,h₁,h₂]) hs
  have hg (z) : σ.avg (fun s => ∑ v ∈ F z, bit (v ∈ s)) ≤ c*n := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (expected_size σ _ ha hσ).trans ?_
    have hsize : ((F z).card:ℝ)*L ≤ T*n^2 := by
      unfold F
      split
      · rename_i h
        exact (frequent_size _ _ _ _).trans (hctrl z h.1 h.2).1
      · simp; positivity
    apply le_of_mul_le_mul_right _ hL
    rw [mul_right_comm]
    refine (mul_le_mul_of_nonneg_right hsize (by positivity : 0 ≤ K/a)).trans_eq ?_
    unfold L degreeCap; field_simp
  have hheight (u : V × V) : ω.avg (fun z => W z u) ≤ L*(D₀*D/n) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hv u.1) hL.le)
    rw [Array.marginal,← Law.mul]
    refine ω.mono fun z => ?_
    unfold W
    split
    · exact box_height _ _ _ hL.le u
    · exact mul_nonneg hL.le (bit_nn _)
  have harea (z) : ∑ u, W z u ≤ T'*n^3/H := by
    unfold W
    split
    · rename_i h
      exact (box_area _ _ _ _).trans (hctrl z h.1 h.2).2
    · rw [sum_const_zero]; positivity
  have hp : ω.avg (fun z => σ.avg (cost2 (W z))) ≤ c*n := by
    refine le_of_sq_le_sq ((cost2_bound σ ω ha hσ W hw (by positivity) hheight harea).trans ?_)
      (by positivity)
    change L*(D₀*D/n)*(T'*n^3/H)*U ≤ _
    have he : L*D₀*T'*U*D ≤ c^2 * H := by
      rw [hH]
      change L*D₀*T'*U*D ≤ c^2 * ((1+L*D₀*T'*U/c^2)*(1+D))
      rw [← mul_assoc,mul_add (c^2) 1 (L*D₀*T'*U/c^2),mul_div_cancel₀ _ (by positivity)]
      linarith only [hU,show 0 ≤ c^2*D by positivity,show 0 ≤ L*D₀*T'*U by positivity,sq_nonneg c]
    calc
      _ = (L*D₀*T'*U*D)*n^2/H := by field_simp
      _ ≤ (c^2*H)*n^2/H := by gcongr
      _ = _ := by field_simp
  have hfreq := (ω.mono hg).trans_eq (ω.const _)
  have hcross := cross_moment σ id ω (anchor E) ha hK.le hσ hJ 1
  rw [pow_one,mul_one_div] at hcross
  unfold ω at *
  linarith only [hgood,hacc,hp,hfreq,hcross,hn',
    mul_le_mul_of_nonneg_left hb hn.le,mul_le_mul_of_nonneg_left hz hn.le]

end Barrier.Product
