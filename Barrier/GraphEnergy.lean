import Barrier.Clear

noncomputable section
namespace Barrier.Sign
open Finset ErdosAsymptotic.Grid Real
open scoped Classical
variable {V I X : Type} [Fintype I] [Fintype V] [DecidableEq V] [Fintype X]

variable (w q : I → ℝ) (P : I → I → Prop) (E : I → Finset V)

def energyCap (ε d : ℝ) := sqrt (512/ε^2)/d^2

theorem chosen_energy (hw : ∀ i, 0 ≤ w i) (hq : ∀ i, 0 ≤ q i)
    (ht : ∑ i, w i ≤ 1) (hu : ∑ j, q j ≤ 1)
    {c ε d : ℝ} (hc : c^2 ≤ 1) (hb : (1.1:ℝ)^2 ≤ 1+c^2/4)
    (he : 0 < ε) (hd : 0 < d)
    (hp : ∀ i j, P i j → (E i ∩ E j).card ≤ 1)
    (s : Screen (I × I) X (kernel (biases E E c) univ))
    (hs : ∀ i x, 0 ≤ s.L i x)
    (hg : ∀ i j, P i j → ε ≤ prob (s.p (i,j)) (clear s w q)) :
    Plant.Frame.Chosen.energy (side q P d) w E (log 1.1) ≤ energyCap ε d := by
  have hn := sum_nonneg (s:=univ) (fun i _ => hw i)
  have hm := sum_nonneg (s:=univ) (fun i _ => hq i)
  have h₁ := twelve w q P E E hc hb hw hq hp s (clear s w q) (by norm_num : (0:ℝ) ≤ 32)
    he (clear_mass s w q hw hq hs P) hg
  have h₂ : inc w q P (gain E) ^ 2 ≤ 512/ε^2 := by
    refine h₁.trans ?_
    calc
      _ ≤ (1:ℝ)^2*(16*(32*(1*1)/ε^2)) := by gcongr
      _ = _ := by ring
  have h₃ := (Real.le_sqrt_of_sq_le h₂)
  rw [energyCap,le_div_iff₀ (sq_pos_of_pos hd),mul_comm]
  exact (high_degree w q P E hw hq hd).trans
    ((mul_le_mul_of_nonneg_left h₃ hm).trans (mul_le_of_le_one_left (by positivity) hu))

variable {c : ℝ} (s : Screen (I × I) X (kernel (biases E E c) univ))

theorem transpose_kernel (a b : I × I) :
    kernel (biases E E c) univ a.swap b.swap = kernel (biases E E (-c)) univ a b := by
  have h (p : I × I) : biases E E c p.swap = biases E E (-c) p := by
    ext v
    simp only [biases,tilt,Prod.fst_swap,Prod.snd_swap];ring
  unfold kernel
  rw [h,h]

def transpose : Screen (I × I) X (kernel (biases E E (-c)) univ) :=
  {swap s with gram := fun a b => ((swap s).gram a b).trans (transpose_kernel E _ _)}

end Barrier.Sign
