import Barrier.Sign12
noncomputable section
namespace Barrier.Sign
open Finset ErdosAsymptotic.Grid
variable {R C V X : Type} [Fintype R] [Fintype C] [Fintype V] [DecidableEq V] [Fintype X]
    (w : R → ℝ) (q : C → ℝ) (P : R → C → Prop)
    (E : R → Finset V)

theorem gram_gain : ∃ (X : Type) (_ : Fintype X), Nonempty (Screen R X (gain E)) := by
  let r i v := if v ∈ E i then Real.sqrt (2/5) else 0
  have hr (i v) : r i v ^ 2 ≤ 1 := by
    unfold r
    split
    · rw [Real.sq_sqrt (by norm_num : 0 ≤ (2/5:ℝ))]; norm_num
    norm_num
  have he : gain E = kernel r univ := by
    funext i j
    rw [gain,← block_prod,kernel]
    refine prod_congr rfl fun v _ => ?_
    by_cases h : v ∈ E i <;> by_cases h' : v ∈ E j <;>
      norm_num [r,h,h',← sq,div_pow,Real.sq_sqrt]
  rw [he]
  obtain ⟨X,inst,s,_⟩ := cube r hr univ
  exact ⟨X,inst,⟨s⟩⟩

theorem convex {G : R → R → ℝ} (s : Screen R X G) (f : C → R → ℝ)
    (hq : ∀ c, 0 ≤ q c) :
    Screen.score G (fun i => ∑ c, q c * f c i) ≤
      (∑ c, q c) * ∑ c, q c * Screen.score G (f c) := by
  have he (x) : s.potential (fun i => ∑ c, q c * f c i) x =
      ∑ c, q c * s.potential (f c) x := by
    simp only [Screen.potential,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  simp_rw [← s.square,he,← Law.mul,← Law.sum]
  rw [← Law.mul]
  refine s.μ.mono fun x => ?_
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun c _ => hq c)
    (fun c _ => mul_nonneg (hq c) (sq_nonneg _)) (fun _ _ => le_of_eq (by ring))

def degree (i : R) := ∑ c, q c * bit (P i c)
theorem combine (hq : ∀ c, 0 ≤ q c) :
    Screen.score (gain E) (fun i => w i * degree q P i) ≤
      (∑ c, q c) * inc w q P (gain E) := by
  obtain ⟨X,_,⟨s⟩⟩ := gram_gain E
  have h := convex q s (fun c i => w i * bit (P i c)) hq
  have he (i) : w i * degree q P i = ∑ c, q c * (w i * bit (P i c)) := by
    rw [degree,mul_sum]; exact sum_congr rfl fun c _ => mul_left_comm _ _ _
  simp_rw [he,inc_identity]
  exact h

end Barrier.Sign
