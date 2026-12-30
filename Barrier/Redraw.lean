import Barrier.Continuation

noncomputable section
namespace Barrier
open Finset ErdosAsymptotic.Grid
variable {V U H X : Type*} [Fintype V] [DecidableEq V] [Fintype U] [Nonempty U]

def Realized (L : Finset X) (A I : X → (V → U) → Prop) (D : (V → U) → Prop)
    (a n : ℝ) (x : V → U) : Prop :=
  a*n/4 ≤ count L (fun v y => A v y ∧ I v y) x ∧ ¬ D x

/-- Ordinary unconditioned redraw of inside labels. Only the one-point
marginals are used. The success and miss tests use the very same sample. -/
theorem redraw (S : V → Prop) (L : Finset X)
    (A I : X → (V → U) → Prop) (D : (V → U) → Prop)
    {n a : ℝ} (hn : 0 < n) (hcard : (L.card : ℝ) ≤ n) (ha : 0 < a)
    (he : ∀ v ∈ L, Reads S (A v)) (hD : Reads S D)
    (hi : ∀ v ∈ L, Reads (fun x => ¬ S x) (I v))
    (hp : ∀ v ∈ L, 1/3 ≤ pr (I v)) :
    a/12 * pr (fun y => a*n ≤ count L A y ∧ ¬ D y) ≤
      pr (Realized L A I D a n) := by
  let R y := a*n ≤ count L A y ∧ ¬D y
  have hR : Reads S R := by
    refine Reads.and ?_ hD.neg
    intro x y hy
    have e : count L A x = count L A y :=
      sum_congr rfl fun v hv => congrArg bit (propext (he v hv x y hy))
    simp only [e]
  let J v y := A v y ∧ I v y
  have hb : (a*n/4 + a/12*n)*pr R ≤ ∑ v ∈ L, pr (fun x => R x ∧ J v x) := by
    rw [show a*n/4+a/12*n = a*n*(1/3) by ring,mul_right_comm]
    refine (mul_le_mul_of_nonneg_right (count_lower L A R (a*n) (fun _ h => h.1))
      (by norm_num : (0:ℝ) ≤ 1/3)).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun v hv => ?_
    have e : pr (fun x => R x ∧ J v x) =
        pr (fun x => R x ∧ A v x) * pr (I v) := by
      rw [← separate (hR.and (he v hv)) (hi v hv)]
      exact pr_congr (fun _ => and_assoc.symm)
    rw [e]
    exact mul_le_mul_of_nonneg_left (hp v hv) (pr_nn _)
  exact (count_tail L J R hn hcard (by positivity) hb).trans
    (pr_mono fun _ h => ⟨h.2,h.1.2⟩)

/-- Data fixed before checking which event is selected. S is the exterior. -/
structure Test (V U X : Type*) where
  S : V → Prop
  step : ℕ
  minimum : (V → U) → Prop
  labels : Finset X
  ready : X → (V → U) → Prop
  inside : X → (V → U) → Prop
  excess : (V → U) → Prop

namespace Test

def active (T : Test V U X) (r : ℕ → V → U → H) (a n : ℝ) (x : V → U) :=
    2*a*n * pr (fun y => part T.S r T.step y = part T.S r T.step x) ≤
      ∑ v ∈ T.labels, pr (fun y => part T.S r T.step y = part T.S r T.step x ∧ T.ready v y)

def success (T : Test V U X) (a n : ℝ) :=
  Realized T.labels T.ready T.inside T.excess a n

structure Valid (T : Test V U X) (B : (V → U) → Prop) (n : ℝ) : Prop where
  card : (T.labels.card : ℝ) ≤ n
  minimum_inside : Reads (fun v => ¬ T.S v) T.minimum
  exterior : ∀ v ∈ T.labels, Reads T.S (T.ready v)
  interior : ∀ v ∈ T.labels, Reads (fun x => ¬ T.S x) (T.inside v)
  marginal : ∀ v ∈ T.labels, 1/3 ≤ pr (T.inside v)
  excess_outside : Reads T.S T.excess
  below : ∀ y, T.excess y → B y

/-- Single center charge, allowing arbitrary selection on the full outcome.
The right hand side is a product of unconditioned probabilities. -/
theorem charge (T : Test V U X) (r : ℕ → V → U → H) (B P : (V → U) → Prop)
    {n a : ℝ} (hn : 0 < n) (ha : 0 < a) (ok : T.Valid B n)
    (hmin : ∀ x, P x → T.minimum x)
    (hact : ∀ x, P x → T.active r a n x)
    (hsafe : ∀ x, P x → ¬ High (obs r T.step) B (a/2) x) :
    a^2/24 * pr P ≤ pr T.minimum * pr (T.success a n) := by
  let Q := project (part T.S r T.step) P
  have h1 : pr P ≤ pr Q * pr T.minimum := by
    rw [← separate (projected_reads T.S r T.step P) ok.minimum_inside]
    exact pr_mono fun x hx => ⟨⟨x,hx,rfl⟩,hmin x hx⟩
  have h2 := continue_projection T.S r T.step B T.excess P T.labels T.ready
    hn ok.card ha ok.excess_outside ok.below hsafe hact
  have h3 := redraw T.S T.labels T.ready T.inside T.excess hn ok.card ha ok.exterior
    ok.excess_outside ok.interior ok.marginal
  calc
    _ ≤ a^2/24 * (pr Q * pr T.minimum) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = pr T.minimum * (a/12 * (a/2 * pr Q)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ a/12)).trans h3) (pr_nn _)

end Test
end Barrier
