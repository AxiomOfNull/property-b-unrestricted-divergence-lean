import Barrier.BothCosts

noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Real Arena
variable {n k U T R : ℕ} [NeZero (size n k)] {F E : Finset V} {r : V → ℕ}
    {s j j₀ lo hi t : ℕ} {g : ℝ}



variable (S : Restrict.Board V I) (rows : Bool → Finset I) (c : Bool)
    (allow : I → I → Prop) {α : ℝ}

def pairBias (z : I × I) : V → ℝ :=
  biasPair (S.edge z.1) (S.edge z.2) S.fresh (47/50)

theorem common_signs :
    ∃ (W : Type) (_ : Fintype W) (σ : Sign.Screen (I × I) W (Sign.kernel (pairBias S) univ))
      (z : W → V → Bool), Sign.Full (pairBias S) σ z := by
  apply Sign.full_cube
  intro i v
  have hx := abs_le.mp (bias_small (S.edge i.1) (S.edge i.2) S.fresh
    (by norm_num : |(47:ℝ)/50| ≤ 49/50) v)
  unfold pairBias
  nlinarith only [hx.1,hx.2]

structure RangeData (n k U T R j₀ hi : ℕ) (g : ℝ) : Prop where
  fits : Fits n k U T R
  lower : 0 ≤ g
  upper : g ≤ 1/2
  small : 2*((U:ℝ)+T)*g ≤ 1
  span_small : |radius n U T| ≤ 1/200
  enough : hi+(j₀+1)*(100*k) ≤ span k U T
  fine : 2*(∑ v, speed S.fresh R v) ≤ k
  width : ∀ b, ∀ i ∈ rows b, |velocity (speed S.fresh R) (S.edge i)-n| ≤ g*n

theorem costs (h : RangeData S rows n k U T R j₀ hi g) (ha : 0 ≤ α)
    (lo : ℕ) (i : I × ℕ) (hi' : i ∈ family rows c j₀) :
    let M := run n k U R S (rows c) (span k U T) 0
    let Y := schedule S (100*k) lo hi allow i
    let r := speed S.fresh R
    Y.localCost M r α n (span k U T) (height j₀) ((n:ℝ)/2) (lightW M Y r α j₀) ∧
    Y.signCost M r (span k U T) (height j₀) ((n:ℝ)/2) (-2*(U:ℝ)/n) (radius n U T)
      (ordinaryW n j₀ Y.F M.edge) := by
  obtain ⟨hm,hj⟩ := mem_product.mp hi'
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  exact both _ _ h.fits (le_trans (by decide : 1 ≤ 100) h₁) h₂ h.lower h.upper h.small ha
    (h.width (!c) _ hm) (h.width c) (speed_le _ h.fits.nonzero) (fun v hv => if_pos hv)
    (window S (rows c) _ _ h.fits).band (profile S (rows c) _ _ h.fits) rfl
    (horizon h.fits h₂ h.enough)

def invoice {W : Type} [Fintype W] (h : RangeData S rows n k U T R j₀ hi g)
    (ha : 0 ≤ α) (lo : ℕ)
    (σ : Sign.Screen (I × I) W (Sign.kernel (pairBias S) univ)) (P : W → Prop) :
    Expense (run n k U R S (rows c) (span k U T) 0) (speed S.fresh R) α n
      (span k U T) (off n k) (family rows c j₀) (schedule S (100*k) lo hi allow) σ P where
  x := -2*(U:ℝ)/n
  δ := radius n U T
  cap := height j₀
  scale := (n:ℝ)/2
  localW i := lightW (run n k U R S (rows c) (span k U T) 0)
    (schedule S (100*k) lo hi allow i) (speed S.fresh R) α j₀
  signW i := ordinaryW n j₀ (S.edge i.1) S.edge
  index i y := (i.1,y.2)
  fine := mesh_fine S h.fits h.fine
  profile := profile S (rows c) _ _ h.fits
  depth := by rw [normalized h.fits];norm_num
  span := h.span_small
  locals i hi' := (costs S rows c allow h ha lo i hi').1
  signs i hi' := (costs S rows c allow h ha lo i hi').2
  bias i _ y _ := by rw [normalized h.fits];rfl

end Barrier.Factory
