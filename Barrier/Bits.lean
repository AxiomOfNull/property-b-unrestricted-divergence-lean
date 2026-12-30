import Barrier.Screen
noncomputable section
namespace Barrier.Sign
open Finset ErdosAsymptotic.Grid ContactEstimates
variable {I : Type}

def coin (r : ℝ) (h : r^2 ≤ 1) : Law Bool where
  p z := if z then (1+r)/2 else (1-r)/2
  nn z := by cases z <;> simp <;> nlinarith [sq_nonneg (1-r),sq_nonneg (1+r)]
  unit := by rw [Fintype.sum_bool]; norm_num; ring

def noise (z : Bool) := coin (if z then 1/2 else -1/2) (by cases z <;> norm_num)
def sign (z : Bool) : ℝ := if z then 1 else -1

theorem bias (r : ℝ) (h : r^2 ≤ 1) :
    Comparison (coin r h).avg ((coin r h).marginal noise).avg
      (fun f => (coin r h).avg (fun z => (noise z).avg (f z))) := by
  intro f u
  have hi : (coin r h).avg f = InMean r f := by
    simp [coin,Law.avg,Fintype.sum_bool,InMean]
  have hj (g : Bool → Bool → ℝ) : (coin r h).avg (fun z => (noise z).avg (g z)) = BitLaw r g := by
    simp only [Law.avg,Fintype.sum_bool,noise,coin,BitLaw]
    norm_num
    ring
  have ho : ((coin r h).marginal noise).avg u = OutMean r u := by
    rw [Law.marginal_avg,hj (fun _ => u)]
    rfl
  dsimp only
  rw [hi,ho,hj (fun x y => f x ^ 2 * u y ^ 2)]
  exact one_bit r h f u

def bitScreen (r : I → ℝ) (h : ∀ i, (r i)^2 ≤ 1) :
    Screen I Bool (fun i j => 1+r i*r j/4) where
  μ := coin 0 (by norm_num)
  p i := coin (r i) (h i)
  T := noise
  L i z := 1 + r i * sign z
  D i z := 1 + r i * sign z/2
  density i z := by cases z <;> norm_num [coin,sign] <;> ring
  output i z := by
    cases z <;> norm_num [Law.marginal,Law.avg,Fintype.sum_bool,noise,coin,sign] <;> ring
  stationary z := by
    cases z <;> norm_num [Law.marginal,Law.avg,Fintype.sum_bool,noise,coin]
  gram i j := by norm_num [Law.avg,Fintype.sum_bool,coin,sign];ring
  compare i := bias (r i) (h i)

def unitLaw : Law Unit where
  p _ := 1
  nn _ := zero_le_one
  unit := by simp

def emptyScreen (I : Type) : Screen I Unit (fun _ _ => 1) where
  μ := unitLaw
  p _ := unitLaw
  T _ := unitLaw
  L _ _ := 1
  D _ _ := 1
  density _ _ := by simp [unitLaw]
  output _ _ := by simp [Law.marginal,Law.avg,unitLaw]
  stationary _ := by simp [Law.marginal,Law.avg,unitLaw]
  gram _ _ := by simp
  compare _ f u := by simp [Law.marginal,Law.avg,unitLaw]

end Barrier.Sign
