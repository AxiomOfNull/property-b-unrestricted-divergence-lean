import Barrier.FourthPrice

noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Real Arena
variable {n k U T R : ℕ} [NeZero (size n k)] {F E : Finset V} {r : V → ℕ}
    {s j j₀ lo hi t : ℕ} {g : ℝ}



variable (M : System V (Fin (size n k)) I) (Y : Stage V I) {α : ℝ}

def ordinaryW (n j₀ : ℕ) (F : Finset V) (edge : I → Finset V) (i : V × I) :=
  levelPrice n j₀ F (edge i.2)

def lightW (r : V → ℕ) (α : ℝ) (j₀ : ℕ) (i : V × I) :=
  ordinaryW n j₀ Y.F M.edge i * (if Y.tooMuch M r α n then 1 else rebate j₀ α)


theorem both (h : Fits n k U T R) (hj : 1 ≤ Y.j) (hu : Y.j ≤ j₀) (hg : 0 ≤ g) (hg' : g ≤ 1/2)
    (hsmall : 2*((U:ℝ)+T)*g ≤ 1) (ha : 0 ≤ α)
    (hf : |velocity r Y.F-n| ≤ g*n) (he : ∀ i ∈ M.rows, |velocity r (M.edge i)-n| ≤ g*n)
    (hr : ∀ v, r v ≤ R) (hfresh : ∀ v ∈ M.fresh, r v = 1)
    {b : V → ℕ} (ht : Band M b r (span k U T)) (hp : Profile M r 0 (-2*(U:ℝ)/n) (fun _ => false))
    (hy : Y.g = 100*k)
    (hz : Schedule (size n k) (span k U T) Y.j Y.g Y.stops Y.start ((n:ℝ)/2)
      (height j₀) (-2*(U:ℝ)/n) (radius n U T)) :
    Y.localCost M r α n (span k U T) (height j₀) ((n:ℝ)/2) (lightW M Y r α j₀) ∧
    Y.signCost M r (span k U T) (height j₀) ((n:ℝ)/2) (-2*(U:ℝ)/n) (radius n U T)
      (ordinaryW n j₀ Y.F M.edge) := by
  have hn : (0:ℝ) < n := by exact_mod_cast h.pos
  have hl := mul_le_mul_of_nonneg_right hg' hn.le
  have hf' : velocity r Y.F ≤ 2*n := by linarith only [hl,(abs_le.mp hf).2]
  have hp' : (n:ℝ)/2 ≤ velocity r Y.F := by linarith only [hl,(abs_le.mp hf).1]
  have baseH : 0 < (n:ℝ)/2 ∧ (n:ℝ)/2 ≤ velocity r Y.F ∧ 1 ≤ height j₀ :=
    ⟨by positivity,hp',by unfold height;linarith⟩
  have hw (t) (hx : t ∈ Y.stops) : Y.start t+1+Y.j*Y.g+Y.g = t+1 := hz.clock t hx
  have hl' (t) (hx : t ∈ Y.stops) : t+1 ≤ span k U T := (hz.clock t hx) ▸ (hz.valid t hx).2.1
  have cost (i : V × I) (hi : i ∈ pairs M Y.F) (t) (hx : t ∈ Y.stops) :
      pairWeight Y.F (M.edge i.2) (size n k) r (-2*(U:ℝ)/n) (Y.start t)
      (Y.start t+1+Y.j*Y.g) (t+1) ≤ ordinaryW n j₀ Y.F M.edge i := by
    obtain ⟨hm,hco⟩ := mem_filter.mp hi
    rw [← hw t hx,hy]
    exact pair_cap h (by have := hw t hx;have := hl' t hx;omega) hj hu hg (by linarith)
      hsmall hf (he _ (mem_product.mp hm).2) (hr i.1) hco
  have nn : 0 ≤ rebate j₀ α := by unfold rebate wide;positivity
  constructor
  · refine ⟨baseH,?_,?_,?_⟩
    · intro t hx
      have h₁ := hz.valid t hx
      have h₂ := hz.speed t hx
      rw [← hz.clock t hx] at h₂
      unfold Stage.localFrame
      split
      · exact ⟨h₁,hz.clock t hx,h₂⟩
      refine ⟨⟨h₁.1,h₁.2.1,h₁.2.2.1,h₁.2.2.2.1,?_⟩,hz.clock t hx,h₂⟩
      intro β hb
      have he : 48*α*n = β := Option.some.inj hb
      exact ⟨he ▸ by positivity,rfl⟩
    · intro i _
      unfold lightW
      exact mul_nonneg (price_nn _ _ _ _) (by split <;> positivity)
    intro i hi t hx
    have hi' : i ∈ pairs M Y.F := by
      unfold Stage.localSystem at hi
      split at hi
      · exact hi
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
      obtain ⟨h₃,h₄⟩ := mem_product.mp h₁
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h₃,((in_restrict M).mp h₄).1⟩,h₂⟩
    have hh := Profile.weight M Y.F (j:=Y.j) (g:=Y.g) hp ht
      (by have := hw t hx;omega : Y.start t ≤ t+1) (hl' t hx) hfresh (by norm_num)
      i (hz.span t hx)
    rw [zero_screen M,mul_one] at hh
    have bound := hh.trans (cost i hi' t hx)
    unfold Stage.localFrame Stage.localSystem lightW
    split
    · simpa only [mul_one] using bound
    change (fourthFrame _ _ _ _).cost M Y.F r * exterior M (t+1) (resid M Y.F i)
      * (size n k:ℝ) ≤ _
    have hh' := fourth_rebate h hj hu ha hf' hp' M (Y.start t)
    rw [← hy] at hh'
    have hext : 0 ≤ exterior M (t+1) (resid M Y.F i) := prod_nonneg fun _ _ => pr_nn _
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh' hext)
      (Nat.cast_nonneg _)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right bound nn)
    exact le_of_eq (by ring)
  refine ⟨baseH,hz,fun i _ => price_nn _ _ _ _,?_⟩
  intro i hi
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
  obtain ⟨h₃,h₄⟩ := mem_product.mp h₁
  exact cost i (mem_filter.mpr ⟨mem_product.mpr ⟨h₃,((in_restrict M).mp h₄).1⟩,h₂⟩)

end Barrier.Factory
