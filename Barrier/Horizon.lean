import Barrier.Preparation

noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Real Arena
variable {n k U T R : ℕ} [NeZero (size n k)] {F E : Finset V} {r : V → ℕ}
    {s j j₀ lo hi t : ℕ} {g : ℝ}

def radius (n U T : ℕ) := 2*((U:ℝ)+T)/n
def height (j₀ : ℕ) := 100*(2*(j₀:ℝ)+2)


theorem radial (h : Fits n k U T R) (ht : t ≤ span k U T) :
    |trend n k U t| ≤ radius n U T :=
  (le_div_iff₀ (show (0:ℝ) < n by exact_mod_cast h.pos)).mpr (trend_size h ht)

theorem horizon (h : Fits n k U T R) (hj : j ≤ j₀)
    (hc : hi+(j₀+1)*(100*k) ≤ span k U T) :
    Schedule (size n k) (span k U T) j (100*k)
      ((Ico lo hi).image fun t => t+(j+1)*(100*k))
      (fun t => t-(j+1)*(100*k)) ((n:ℝ)/2) (height j₀)
      (-2*(U:ℝ)/n) (radius n U T) := by
  let G := 100*k
  have hh : (j+1)*G ≤ (j₀+1)*G := Nat.mul_le_mul_right G (Nat.succ_le_succ hj)
  have ht (s) (hs : s ∈ Ico lo hi) : s+1+j*G+G ≤ span k U T := by
    rw [show s+1+j*G+G = s+1+(j+1)*G by ring]
    exact le_trans (Nat.add_le_add (mem_Ico.mp hs).2 hh) hc
  constructor
  · intro t ht'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht'
    rw [Nat.add_sub_cancel]
    exact ⟨by simp [ordinary];omega,ht u hu,by simp [ordinary];omega,le_rfl,by simp [ordinary]⟩
  · intro t ht'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht'
    simp only [Nat.add_sub_cancel,ordinary,Rows.Frame.w];ring
  · intro t ht'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht'
    rw [Nat.add_sub_cancel]
    have hb : u+(j+1)*G+1-(u+1-j*G) ≤ (2*j₀+2)*G := by
      have := Nat.mul_le_mul_right G hj
      rw [Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.mul_assoc];omega
    have h₁ : width (u+1-j*G) (u+(j+1)*G+1) ≤ (2*(j₀:ℝ)+2)*G := by
      unfold width;exact_mod_cast hb
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁
      (by norm_num : (0:ℝ) ≤ 100)) (by positivity : (0:ℝ) ≤ n/2)).trans ?_
    unfold height size
    change _ ≤ _ * ((G*n:ℕ):ℝ)
    push_cast
    nlinarith [show (0:ℝ) ≤ (2*(j₀:ℝ)+2)*G*n by positivity]
  intro t ht'
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht'
  rw [Nat.add_sub_cancel]
  exact radial h (by have := ht u hu;omega : u ≤ span k U T)

end Barrier.Factory
