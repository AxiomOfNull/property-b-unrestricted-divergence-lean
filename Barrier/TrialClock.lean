import Barrier.MaskJoint

noncomputable section
namespace Barrier.Triples
open Finset ErdosAsymptotic.Grid Plant
open scoped Classical
variable {V I Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]

structure Plan (V I U : Type) [Fintype V] where
  law : Law V
  time : V → U → ℕ
  A : I → Finset V
  L : I → V
  a : I → ℝ
  r : V → ℝ
  n : ℝ
  Q : ℝ
  H : ℝ
  D : ℝ

variable {U : Type} [Fintype U] [Nonempty U]
namespace Plan
variable (p : Plan V I U) (d c w : ℕ) (S : Finset V)

def R := cell p.time w S
def seen (v : V) (u : U) := if v ∈ S then p.time v u else 0
def above (v : V) (u : U) := d < p.seen S v u
def trial : Trial V I (Draw V U) :=
  ⟨mass p.law (p.R w S),fun x v => p.seen S v (x.1 v),Prod.snd,d,c,p.A,p.L,p.a,p.r,
    p.n,p.Q,p.H,p.D,pr (box (p.R w S))⟩

structure Valid : Prop where
  speed : ∀ v, 0 ≤ p.r v
  weights : ∀ i, 0 ≤ p.a i
  base : 0 < p.n
  cap : 0 < p.Q
  loss : 1 ≤ p.D
  small : 0 ≤ p.H
  enough : p.n ≤ p.Q*p.H
  draw : ∀ i, p.law.p (p.L i) ≤ p.a i/p.n

def highBound := ∀ v, probAt (p.R w S) v (p.above d S v) ≤ p.D*p.r v/p.n
def cheap (Z : Finset V) := Discount (p.R w S) (p.above c S) Z p.H

theorem bounds (h : p.Valid) (ho : d ≤ c) : (p.trial d c w S).Bounds :=
  ⟨mass_nn _ _,h.speed,h.weights,h.base,h.cap,h.loss,h.small,pr_nn _,h.enough,ho,
    (mass_sum _ _).le⟩

theorem upper (hu : p.highBound d w S) (v : V) :
    wt (p.trial d c w S).μ (fun x => (p.trial d c w S).high x v) ≤
      (p.trial d c w S).B * ((p.trial d c w S).D*(p.trial d c w S).r v/(p.trial d c w S).n) := by
  let A := p.above d S
  change wt (mass p.law (p.R w S)) (fun x => A v (x.1 v)) ≤ _
  rw [mass_fst p.law (p.R w S) (fun x => A v (x v))]
  have he := box_inter (p.R w S) A {v}
  simp only [mem_singleton,forall_eq,prod_singleton] at he
  exact he.le.trans (mul_le_mul_of_nonneg_left (hu v) (pr_nn _))

end Plan
end Barrier.Triples
