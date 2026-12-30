import Barrier.TailDiscount

noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Real Arena
variable {n k U T R : ℕ} [NeZero (size n k)] {F E : Finset V} {r : V → ℕ}
    {s j j₀ lo hi t : ℕ} {g : ℝ}



variable {w d c L : ℕ} {b : V → ℕ} (M : System V (Fin (size n k)) I)
    {z : V → Bool}


theorem decay (h : Fits n k U T R) (hs : s ≤ span k U T) (hw : w ≤ span k U T)
    (hu : w ≤ s+(j+2)*(100*k)) {l : ℕ} (hl : l*(100*k) ≤ t-s)
    (hg : 0 ≤ g) (hsmall : 2*((U:ℝ)+T)*g ≤ 1)
    (hf : |velocity r F-n| ≤ g*n) (he : |velocity r E-n| ≤ g*n)
    (hF : 98/100*(n:ℝ) ≤ velocity r F) {v : V} (hr : r v ≤ R) (hc : E ∩ F = {v}) :
    (-(trend n k U s)-((t-s:ℕ):ℝ)/(2*size n k))*velocity r F +
      trend n k U w*velocity r (E \ F) ≤ 7+2*(j:ℝ)-49/100*l := by
  have hd := displacement h hu
  push_cast at hd
  have hh := delta_one h hw hr
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (r v)),← abs_mul] at hh
  have hx : velocity r (E \ F) + r v = velocity r E := by
    have h₁ := sum_sdiff (f:=fun x => (r x:ℝ)) (show E ∩ F ⊆ E from inter_subset_left)
    rw [sdiff_inter_self_left,hc,sum_singleton] at h₁
    exact h₁
  have h₁ : 49/100*(l:ℝ) ≤ ((t-s:ℕ):ℝ)/(2*size n k)*velocity r F := by
    have hD : (0:ℝ) < size n k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    rw [div_mul_eq_mul_div _ _ (velocity r F),le_div_iff₀ (by positivity)]
    have ht : (l:ℝ)*(100*k) ≤ ((t-s:ℕ):ℝ) := by exact_mod_cast hl
    have hprod := mul_le_mul ht hF (by positivity) (by positivity)
    unfold size;push_cast
    linarith only [hprod]
  rw [show velocity r (E \ F) = velocity r E - r v by linarith only [hx]]
  linarith only [hd,h₁,(abs_le.mp hh).1,(abs_le.mp (centered h hs hg hsmall hf)).1,
    (abs_le.mp (centered h hw hg hsmall he)).2]

theorem sharp (h : Fits n k U T R) (ht : Band M b r (span k U T))
    (hp : Profile M r 0 (-2*(U:ℝ)/n) z) (hs : s ≤ t) (ht' : t ≤ span k U T)
    (hw : w ≤ span k U T) (hu : w ≤ s+(j+2)*(100*k)) {l : ℕ} (hl : l*(100*k) ≤ t-s)
    (hg : 0 ≤ g) (hsmall : 2*((U:ℝ)+T)*g ≤ 1)
    (hf : |velocity r F-n| ≤ g*n) (he : |velocity r E-n| ≤ g*n)
    (hF : 98/100*(n:ℝ) ≤ velocity r F) {v : V} (hr : r v ≤ R) (hc : E ∩ F = {v}) :
    (∏ v ∈ F, density M s t v) * exterior M w (E \ F) ≤
      (1/2:ℝ)^F.card * (1/2:ℝ)^(E \ F).card * exp (7+2*(j:ℝ)-49/100*l) := by
  have hx (v) : 2*prefixProb M w v = 1+trend n k U w*(r v:ℝ) := by
    rw [Profile.through M hp ht hw];simp [trend]
  have ha := factor_bound F _ _ (density_nn M s t) (damped M ht hp hs ht')
  have hb := factor_bound (E \ F) (prefixProb M w) _ (fun _ => pr_nn _) hx
  refine (mul_le_mul ha hb (prod_nonneg fun _ _ => pr_nn _) (by positivity)).trans ?_
  rw [mul_mul_mul_comm,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (decay h (hs.trans ht') hw hu hl hg hsmall hf he hF hr hc)) (by positivity)


/-- The small-group and early-maximum alternatives have the same
summable exponential envelope after the low-window charge. -/
theorem combine_tail (j : ℕ) (small : Bool) :
    let l := if small then j-1 else 0
    let u := if small then j else 2*j
    concession u * ((4/3:ℝ)^l * exp (7+2*(j:ℝ)-49/100*l)) ≤
      100 * exp (10-(j:ℝ)/20) := by
  intro l u
  have hh : (4/3:ℝ)^l ≤ exp ((l:ℝ)*(1/3)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp (1/3)]) _
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh
    (exp_pos _).le) (by unfold concession;positivity : 0 ≤ concession u)) ?_
  unfold concession
  rw [mul_assoc,← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  dsimp [l,u]
  have hj : (j:ℝ) ≤ ((j-1:ℕ):ℝ)+1 := by exact_mod_cast (by omega : j ≤ j-1+1)
  cases small <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat,Nat.cast_zero]
    <;> linarith

end Barrier.Factory
