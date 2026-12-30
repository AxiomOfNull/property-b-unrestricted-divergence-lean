import Barrier.Fee
import Asymptotic.Omission
import Mathlib.Analysis.SpecialFunctions.Log.Basic
noncomputable section
namespace Barrier.Triples
open Finset ErdosAsymptotic.Grid Plant
open scoped Classical
variable {V I Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]

/-- The same mass operator is used for all events at a mask, without
dividing by the probability of the mask. -/
def wt (μ : Ω → ℝ) (P : Ω → Prop) := ∑ ω, μ ω * bit (P ω)

theorem wt_nn {μ : Ω → ℝ} (h : ∀ x, 0 ≤ μ x) (P : Ω → Prop) :
    0 ≤ wt μ P := sum_nonneg fun x _ => mul_nonneg (h _) (bit_nn _)

theorem cover {μ : Ω → ℝ} (h : ∀ x, 0 ≤ μ x) {P : Ω → Prop}
    (s : Finset I) (Q : I → Ω → Prop) (hc : ∀ ω, P ω → ∃ i ∈ s, Q i ω) :
    wt μ P ≤ ∑ i ∈ s, wt μ (Q i) := by
  unfold wt
  rw [sum_comm (s:=s)]
  refine sum_le_sum fun ω _ => ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (h _)
  by_cases hp : P ω
  · obtain ⟨i,hi,hq⟩ := hc ω hp
    refine le_trans ?_ (single_le_sum (f:=fun j => bit (Q j ω)) (fun _ _ => bit_nn _) hi)
    rw [bit_pos hp,bit_pos hq]
  rw [bit_neg hp]
  exact sum_nonneg fun _ _ => bit_nn _

theorem either {μ : Ω → ℝ} (h : ∀ x, 0 ≤ μ x) {P : Ω → Prop} (Q R : Ω → Prop)
    (hc : ∀ ω, P ω → Q ω ∨ R ω) : wt μ P ≤ wt μ Q + wt μ R := by
  unfold wt
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (h _)
  by_cases hp : P x
  · rw [bit_pos hp]
    rcases hc x hp with hh|hh
    · rw [bit_pos hh];exact le_add_of_nonneg_right (bit_nn _)
    rw [bit_pos hh];exact le_add_of_nonneg_left (bit_nn _)
  rw [bit_neg hp];exact add_nonneg (bit_nn _) (bit_nn _)

structure Trial (V I Ω : Type) where
  μ : Ω → ℝ
  time : Ω → V → ℕ
  label : Ω → Fin 3 → V
  d : ℕ
  c : ℕ
  A : I → Finset V
  L : I → V
  a : I → ℝ
  r : V → ℝ
  n : ℝ
  Q : ℝ
  H : ℝ
  D : ℝ
  B : ℝ

namespace Trial
variable (t : Trial V I Ω)
def high (x : Ω) (v : V) := t.d < t.time x v
def trace (x : Ω) (U : Finset V) := U.filter (t.high x)
def low (x : Ω) (U : Finset V) := (U.filter fun v => t.c < t.time x v).card ≤ 1
def win (J : Finset I) (x : Ω) :=
  ∃ (i : Fin 3 → I) (y : Fin 3 → V), Function.Injective y ∧ t.low x (t.A (i 0)) ∧
    ∀ k, i k ∈ J ∧ t.label x k = t.L (i k) ∧ y k ∈ t.A (i k) ∧ t.high x (y k) ∧
      ∀ z ∈ t.A (i k), z ≠ y k → t.time x z < t.time x (y k)

def q (J : Finset I) := ∑ i ∈ J, t.a i
def occ (J : Finset I) (v : V) := ∑ i ∈ J, if v ∈ t.A i then t.a i else 0
def miss (J : Finset I) (v : V) := ∑ i ∈ J, if v ∉ t.A i then t.a i else 0
def common (J : Finset I) := univ.filter fun v => 2*t.miss J v ≤ t.q J
def rare (J : Finset I) := ∑ v ∈ univ \ t.common J, t.r v*t.occ J v

structure Bounds : Prop where
  nn : ∀ ω, 0 ≤ t.μ ω
  speed : ∀ v, 0 ≤ t.r v
  weights : ∀ i, 0 ≤ t.a i
  base : 0 < t.n
  cap : 0 < t.Q
  loss : 1 ≤ t.D
  small : 0 ≤ t.H
  mass : 0 ≤ t.B
  enough : t.n ≤ t.Q*t.H
  order : t.d ≤ t.c
  sum : (∑ x, t.μ x) ≤ t.B

def thin (U : Finset V) : Prop :=
  wt t.μ (fun x => t.low x U) ≤ t.H*t.B ∧
  (∀ v, wt t.μ (fun x => t.low x U ∧ t.high x v) ≤ t.H*t.B*(t.D*t.r v/t.n)) ∧
  (∀ v l i, wt t.μ (fun x => t.low x U ∧ t.high x v ∧ t.label x l = t.L i) ≤
    t.H*t.B*(t.D*t.r v/t.n)*(t.a i/t.n)) ∧
  (∀ v l k i j, l ≠ k → wt t.μ (fun x => t.low x U ∧ t.high x v ∧
    t.label x l = t.L i ∧ t.label x k = t.L j) ≤
    t.H*t.B*(t.D*t.r v/t.n)*(t.a i/t.n)*(t.a j/t.n)) ∧
  (∀ v w l k i j, v ≠ w → l ≠ k → wt t.μ (fun x => t.low x U ∧ t.high x v ∧
    t.high x w ∧ t.label x l = t.L i ∧ t.label x k = t.L j) ≤
    t.H*t.B*(t.D*t.r v/t.n)*(t.D*t.r w/t.n)*(t.a i/t.n)*(t.a j/t.n))

structure Inputs (J : Finset I) : Prop extends t.Bounds where
  upper : ∀ v, wt t.μ (fun x => t.high x v) ≤ t.B*(t.D*t.r v/t.n)
  tail : ∀ i ∈ J, t.thin (t.A i)
  typical : t.thin (t.common J) ∨ t.n*t.q J ≤ t.D*t.rare J

end Trial
end Barrier.Triples
