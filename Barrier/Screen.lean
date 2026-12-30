import Barrier.Posterior
import EXPERIMENTS.Sign

noncomputable section
namespace Barrier.Sign
open Finset ErdosAsymptotic.Grid ContactEstimates

variable {I X Y : Type} [Fintype X] [Fintype Y]

/-- A common noise kernel with input and output likelihood ratios on the
same reference law. The correlation matrix is part of the specification. -/
structure Screen (I X : Type) [Fintype X] (G : I → I → ℝ) where
  μ : Law X
  p : I → Law X
  T : X → Law X
  L : I → X → ℝ
  D : I → X → ℝ
  density : ∀ i x, (p i).p x = μ.p x * L i x
  output : ∀ i x, ((p i).marginal T).p x = μ.p x * D i x
  stationary : ∀ x, (μ.marginal T).p x = μ.p x
  gram : ∀ i j, μ.avg (fun x => D i x * D j x) = G i j
  compare : ∀ i, Comparison (p i).avg ((p i).marginal T).avg
    (fun f => (p i).avg (fun x => (T x).avg (f x)))

theorem pair_rule (p : Law X) (q : Law Y) (A : X → Law X) (B : Y → Law Y) (z : X × Y) :
    ((p.pair q).marginal (fun x => (A x.1).pair (B x.2))).p z =
    (p.marginal A).p z.1 * (q.marginal B).p z.2 := by
  rw [Law.marginal,Law.marginal,Law.marginal]
  simp only [Law.pair_avg]
  change p.avg (fun x => q.avg (fun y => (A x).p z.1 * (B y).p z.2)) = _
  simp only [Law.mul,Law.mul']

theorem pair_mean (p : Law X) (q : Law Y) (A : X → Law X) (B : Y → Law Y) (u : X × Y → ℝ) :
    ((p.pair q).marginal (fun x => (A x.1).pair (B x.2))).avg u =
    (p.marginal A).avg (fun x => (q.marginal B).avg fun y => u (x,y)) := by
  rw [← Law.pair_avg _ _ u]
  exact sum_congr rfl fun z _ => by rw [pair_rule]; rfl

theorem tensor_compare {G H : I → I → ℝ} (a : Screen I X G) (b : Screen I Y H) (i : I) :
    Comparison ((a.p i).pair (b.p i)).avg
      (((a.p i).pair (b.p i)).marginal (fun z => (a.T z.1).pair (b.T z.2))).avg
      (fun f => ((a.p i).pair (b.p i)).avg (fun z => ((a.T z.1).pair (b.T z.2)).avg (f z))) := by
  intro f u
  have hh := tensor (b.compare i) (a.compare i) (fun _ _ h =>
    (a.p i).mono fun x => (a.T x).mono (h x)) f u
  dsimp only at hh ⊢
  rw [Law.pair_avg,pair_mean,Law.pair_avg]
  refine hh.trans ?_
  refine (a.p i).mono fun x => ?_
  rw [Law.commute (a.T x) (b.p i)]
  refine (b.p i).mono fun y => ?_
  rw [Law.pair_avg]
  
def tensorScreen {G H : I → I → ℝ} (a : Screen I X G) (b : Screen I Y H) :
    Screen I (X × Y) (fun i j => G i j * H i j) where
  μ := a.μ.pair b.μ
  p i := (a.p i).pair (b.p i)
  T z := (a.T z.1).pair (b.T z.2)
  L i z := a.L i z.1 * b.L i z.2
  D i z := a.D i z.1 * b.D i z.2
  density i z := by
    change (a.p i).p z.1 * (b.p i).p z.2 = a.μ.p z.1 * b.μ.p z.2 * _
    rw [a.density,b.density,mul_mul_mul_comm]
  output i z := by
    rw [pair_rule,a.output,b.output,mul_mul_mul_comm];rfl
  stationary z := by rw [pair_rule,a.stationary,b.stationary];rfl
  gram i j := by
    rw [Law.pair_avg]
    simp_rw [mul_mul_mul_comm (a.D i _) (b.D i _) (a.D j _) (b.D j _),
      Law.mul,Law.mul',a.gram,b.gram]
  compare := tensor_compare a b

end Barrier.Sign
