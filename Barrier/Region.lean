import Barrier.ListTheorem
import Barrier.Variation

noncomputable section
namespace Barrier.Plant
open Finset ErdosAsymptotic.Grid Series Real
variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C]
    (μ : Law C) (F : C → Finset V)

def words (S : Finset V) := Law.word (Fin 8) (fun v => bit (v ∈ S))

theorem dot (S T : Finset V) :
    ∑ z, words S z * words T z = ((S ∩ T).card:ℝ)^8 := by
  simp only [words,Law.word,← prod_mul_distrib,← Array.bit_and,← mem_inter]
  exact (Law.word_sum (Fin 8) (fun v => bit (v ∈ S ∩ T))).trans
    (by rw [Array.sum_member,Fintype.card_fin])

theorem norm {a K : ℝ} (ha : 0 < a) (h : SelfBound μ F a K) :
    ∑ z, (μ.avg fun i => words (F i) z)^2 ≤ Matrix.momentCap (a/3) K 8 := by
  have he (z) : (μ.avg fun i => words (F i) z)^2 =
      (μ.pair μ).avg (fun p => words (F p.1) z * words (F p.2) z) := by
    simp only [Law.pair_avg,Law.mul,Law.mul',sq]
  simp_rw [he]
  rw [← Law.sum (μ.pair μ) univ (fun p z => words (F p.1) z * words (F p.2) z)]
  simp_rw [dot]
  exact Array.ordinary_moment (μ.pair μ) (Array.common F)
    (fun _ => by unfold Array.common; positivity) 8 ha h

def radius (a K α : ℝ) := sqrt (Matrix.momentCap (a/3) K 8) / α^8

theorem narrow (W : Finset V) (P : C → Prop) {a K α n : ℝ}
    (ha : 0 < a) (hK : 0 < K) (hα : 0 < α) (hn : 0 < n) (h : SelfBound μ F a K)
    (hp : ∀ i, P i → α*n ≤ ((W ∩ F i).card:ℝ)) :
    prob μ P ≤ radius a K α * ((W.card:ℝ)/n^2)^4 := by
  let R := Matrix.momentCap (a/3) K 8
  have hr : 0 ≤ R := by unfold R Matrix.momentCap; positivity
  have hu : prob μ P * (α*n)^8 ≤ μ.avg fun i => ((W ∩ F i).card:ℝ)^8 := by
    rw [prob,← Law.mul']
    refine μ.mono fun i => ?_
    by_cases hi : P i
    · rw [bit_pos hi,one_mul]; exact pow_le_pow_left₀ (by positivity) (hp i hi) _
    · rw [bit_neg hi,zero_mul]; positivity
  have he : μ.avg (fun i => ((W ∩ F i).card:ℝ)^8) =
      ∑ z, words W z * μ.avg (fun i => words (F i) z) := by
    simp_rw [← Law.mul]
    rw [← Law.sum μ univ (fun i z => words W z * words (F i) z)]
    simp_rw [dot]
  rw [he] at hu
  have hcs := sum_mul_sq_le_sq_mul_sq univ (words W) (fun z => μ.avg fun i => words (F i) z)
  have hw : ∑ z, words W z ^ 2 = (W.card:ℝ)^8 := by
    simp_rw [sq,dot,inter_self]
  rw [hw] at hcs
  have hz : prob μ P * (α*n)^8 ≤ (W.card:ℝ)^4 * sqrt R := by
    refine hu.trans (le_of_sq_le_sq (hcs.trans ?_) (by positivity))
    rw [mul_pow,Real.sq_sqrt hr,← pow_mul]
    exact mul_le_mul_of_nonneg_left (norm μ F ha h) (by positivity)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (α*n)^8)
  refine hz.trans_eq ?_
  unfold radius R
  field_simp

end Barrier.Plant
