import Barrier.Financing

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

def concession (j : ℕ) := 100 * exp (2 - (19/10)*(j:ℝ))

theorem low_rate (h : Fits n k U T R) {e : ℝ}
    (hr : ∀ i ∈ pairs M F, 99/100*(n:ℝ)+(n/2:ℝ)/e ≤ velocity r (resid M F i))
    (hp : ∀ v, prefixProb M w v ≤ 51/100)
    (ht : j*(100*k) ≤ w-c) :
    CoverRate M F r ((n:ℝ)/2) e (concession j) (99/100*n) c w := by
  refine ⟨hr,1/100,51/100,by norm_num,by norm_num,by norm_num,hp,?_⟩
  have hk : (0:ℝ) < k := by exact_mod_cast h.fine
  have hn : (0:ℝ) < n := by exact_mod_cast h.pos
  have hh : 99/100*(j:ℝ) ≤ 99/100*(n:ℝ)*((w-c:ℕ):ℝ)/size n k := by
    rw [le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (size n k)) : (0:ℝ) < size n k)]
    have hw : (j:ℝ)*(100*k) ≤ ((w-c:ℕ):ℝ) := by exact_mod_cast ht
    unfold size
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hw hn.le]
  unfold concession
  rw [← mul_assoc,show (1:ℝ)/100*100 = 1 by norm_num,one_mul]
  exact Real.exp_le_exp.mpr (by linarith only [hh,Nat.cast_nonneg (α:=ℝ) j])

theorem damped (ht : Band M b r L) (hp : Profile M r 0 (-2*(U:ℝ)/n) z)
    (hs : s ≤ t) (hm : t ≤ L) (v : V) :
    2*density M s t v =
      1 + (-(trend n k U s)-((t-s:ℕ):ℝ)/(2*size n k))*(r v:ℝ) := by
  rw [Band.density_eq M ht (hs.trans hm),present M ht hs hm]
  have hh := Profile.through M hp ht (hs.trans hm) v
  simp only [ite_self,zero_mul,add_zero] at hh
  unfold trend
  rw [show ((t-s:ℕ):ℝ)/(2*size n k) = ((t-s:ℕ):ℝ)/size n k/2 by ring]
  rw [mul_div_assoc (r v:ℝ)]
  linarith only [hh,suffix_eq M s v]

theorem factor_bound (F : Finset V) (f : V → ℝ) (a : ℝ)
    (hf : ∀ v, 0 ≤ f v) (ha : ∀ v, 2*f v = 1+a*(r v:ℝ)) :
    (∏ v ∈ F, f v) ≤ (1/2:ℝ)^F.card * exp (a * velocity r F) := by
  rw [velocity,mul_sum,Real.exp_sum,← prod_const,← prod_mul_distrib]
  exact prod_le_prod₀ (fun v _ => hf v) fun v _ => by
    linarith only [ha v,Real.add_one_le_exp (a*(r v:ℝ))]

end Barrier.Factory
