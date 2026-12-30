module
public import Asymptotic.PhaseSum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section
noncomputable section
namespace ErdosAsymptotic.Colour
open Real

/-- The two exponential inequalities are intentionally loose.
Only the mesh depends on the ambient type. -/
structure Setup (k v N step J a b : ℕ) : Prop where
  hk : 10 ≤ k
  hj : 10 ≤ J
  hjk : J ≤ k
  hn : N = k*step
  hs : 0 < step
  ha : 2*a+200*J*step = N
  hb : b = a+200*J*step
  hv : 2*(v:ℝ) ≤ a
  collision : (v:ℝ)^2 / N ≤ 1/4
  low : (N:ℝ)/4 ≤ (a:ℝ)-J*step
  upper : b+4*J*step ≤ N
  win : ∀ j : ℕ, 10 ≤ j → j ≤ J → (b:ℝ)+j*step+step ≤ N*(1/2+1/(j:ℝ))
  cost : (J:ℝ)^3 * exp (8*J) ≤ k
  size : (k:ℝ) ≤ exp (40*J)

def thresholdK : ℕ := ⌈exp 200⌉₊

theorem choose_J {k : ℕ} (h : thresholdK ≤ k) :
    ∃ J : ℕ, 10 ≤ J ∧ 2000*J^2 ≤ k ∧
      (J:ℝ)^3 * exp (8*J) ≤ k ∧ (k:ℝ) ≤ exp (40*J) := by
  have h₀ : exp 200 ≤ (k:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr h)
  have hk := (exp_pos _).trans_le h₀
  have ht : (200:ℝ) ≤ log k := (le_log_iff_exp_le hk).mpr h₀
  let J := ⌊log (k:ℝ)/20⌋₊
  have h₁ : (J:ℝ) ≤ log k/20 := Nat.floor_le (by linarith)
  have h₂ : log (k:ℝ)/20 < J+1 := Nat.lt_floor_add_one _
  have hj : 10 ≤ J := (Nat.le_floor (by linarith : ((10:ℕ):ℝ) ≤ log (k:ℝ)/20))
  have hj' : (10:ℝ) ≤ J := by exact_mod_cast hj
  have he : exp (20*J) ≤ k := (le_log_iff_exp_le hk).mp (by linarith)
  refine ⟨J,hj,?_,?_,(log_le_iff_le_exp hk).mp (by linarith)⟩
  · have h₃ := pow_div_factorial_le_exp (20*(J:ℝ)) (by positivity) 3
    norm_num [Nat.factorial] at h₃
    have h₄ : 2000*(J:ℝ)^2 ≤ k := by
      nlinarith [mul_nonneg (sq_nonneg (J:ℝ)) (sub_nonneg.mpr hj')]
    exact_mod_cast h₄
  · have h₃ := pow_div_factorial_le_exp (12*(J:ℝ)) (by positivity) 3
    norm_num [Nat.factorial] at h₃
    calc
      _ ≤ exp (12*J) * exp (8*J) := mul_le_mul_of_nonneg_right
        (by linarith [show 0 ≤ (J:ℝ)^3 by positivity]) (exp_pos _).le
      _ = exp (20*J) := by rw [← exp_add]; congr 1; ring
      _ ≤ _ := he

theorem setup_exists {k : ℕ} (h : thresholdK ≤ k) (v : ℕ) :
    ∃ N step J a b : ℕ, Setup k v N step J a b := by
  obtain ⟨J,hj,hk,hcost,hsize⟩ := choose_J h
  have hw : 1000*J ≤ k := by nlinarith
  have hk' : 10 ≤ k := by omega
  let m := 4*(v^2+v+1)
  let step := 2*m
  let N := k*step
  let a := (k-200*J)*m
  let b := a+200*J*step
  have hs : 0 < step := by unfold step m; omega
  have hn : 0 < N := Nat.mul_pos (by omega) hs
  have ha : 2*a+200*J*step = N := by
    unfold N a step
    rw [Nat.sub_mul]
    have hle := Nat.mul_le_mul_right m (show 200*J ≤ k by omega)
    rw [show 200*J*(2*m) = 2*(200*J*m) by ring, ← Nat.mul_add, Nat.sub_add_cancel hle]
    ring
  have h₁ : 1000*(J*step) ≤ N := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hw
  have ha' : 2*a+200*(J*step) = N := by rw [← Nat.mul_assoc 200]; exact ha
  have hv : 2*v ≤ a := by
    have hm : m ≤ a := Nat.le_mul_of_pos_left m (by omega)
    unfold m at hm
    omega
  have hv' : 4*v^2 ≤ N := by
    have hm : step ≤ N := Nat.le_mul_of_pos_left _ (by omega)
    unfold step m at hm
    omega
  refine ⟨N,step,J,a,b,hk',hj,by omega,rfl,hs,ha,rfl,by exact_mod_cast hv,?_,?_,?_,?_,hcost,hsize⟩
  · rw [div_le_div_iff₀ (Nat.cast_pos.mpr hn) (by norm_num),one_mul,mul_comm]
    exact_mod_cast hv'
  · have h₂ : (N:ℝ) + 4*((J:ℝ)*step) ≤ 4*a := by
      exact_mod_cast (show N+4*(J*step) ≤ 4*a by omega)
    linarith
  · unfold b
    rw [Nat.mul_assoc 200,Nat.mul_assoc 4]
    omega
  · intro j hj₀ hj₁
    have h₂ : (2:ℝ)*b = N+200*(J:ℝ)*step := by
      exact_mod_cast (show 2*b = N+200*J*step by unfold b; omega)
    have h₃ : 2000*(J:ℝ)^2*step ≤ N := by exact_mod_cast Nat.mul_le_mul_right step hk
    have h₄ : (j:ℝ) ≤ J := by exact_mod_cast hj₁
    have hjp : (0:ℝ) < j := Nat.cast_pos.mpr (by omega)
    have hjs : (1:ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
    rw [mul_add,mul_one_div (N:ℝ) (j:ℝ),← sub_le_iff_le_add',le_div_iff₀ hjp]
    have h₅ : (b:ℝ) + j*step + step - N * (1/2) ≤ 102*J*step := by
      nlinarith [mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg (α := ℝ) step),
        mul_le_mul_of_nonneg_right hjs (Nat.cast_nonneg (α := ℝ) step)]
    refine (mul_le_mul_of_nonneg_right h₅ hjp.le).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 102*(J:ℝ)*step),
      show 0 ≤ (J:ℝ)^2*step by positivity]

end ErdosAsymptotic.Colour
