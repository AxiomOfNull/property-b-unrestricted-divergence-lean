import Barrier.Cheap

noncomputable section
namespace Barrier.ShortCut
open Finset ErdosAsymptotic.Grid Real Plant
open scoped Classical
variable {V I C : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Rows Factory Restrict
variable (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R l : ℕ} [NeZero (size n k)] {a A η X B g : ℝ}



variable {s t : ℕ} {F : Finset V} {d : ℝ}


open ErdosAsymptotic.Colour




def ReadyGrid (n j T R m b : ℕ) (g d : ℝ) :=
  ∃ (k U J : ℕ) (_ : NeZero (size n k)) (h : Fits n k U T R),
    b+4*m < U ∧ b+(j+1)+m ≤ T ∧ 4*m ≤ J ∧ 2*((U:ℝ)+T)*g ≤ 1 ∧
    2*(∑ v, speed S.fresh R v) ≤ k ∧
    |Factory.radius n U T| ≤ 1/200 ∧ 800*(Factory.radius n U T)^2*n ≤ 1 ∧
    Outside S (usual S q n g) n k U T R m J j b h d

theorem balanced (hs : Pruned q S A n η X B g) (hA : 0 < A)
    (hg : 0 < g) (hg' : g ≤ 1/2) (ha : 0 < a) (hd : 20*a < d)
    (ht : 2 ≤ a*n) {b m j : ℕ} (hm : 100 ≤ m) (hb : 0 < b)
    (hw : 4*(factor a B * scaleCost A (5*m)) ≤ (b:ℝ)*(5*m:ℕ)*a)
    (hcost : riskCost q A a d X B (5*m) ≤ 1/16)
    (ho : ReadyGrid S q n j T ⌈1/η⌉₊ m b g d) :
    Balanced S q n j T ⌈1/η⌉₊ g := by
  obtain ⟨k,U,J,inst,h,hu,hev,hJ,hsmall,hgrid,hspan,hδ,hout⟩ := ho
  let rows := usual S q n g
  have live (c) (i) (hi : i ∈ rows c) : S.live c i := (mem_filter.mp hi).2.1
  have hf (c) (i) (hi : i ∈ rows c) :
      |velocity (speed S.fresh ⌈1/η⌉₊) (S.edge i)-n| ≤ g*n := by
    rw [velocity_eq S hs.reduced.sound hs.scale.speed i]
    exact (mem_filter.mp hi).2.2.le
  obtain ⟨hi,sum,h₁,h₂⟩ := full_rate S q rows h hA hs live hg.le (by linarith only [hg'])
    hsmall hf hgrid hs.scale.speed ha hd ht hm hb hu hev hw hcost hout
  exact ⟨k,U,m,J,inst,h,fun _ => 0,hi,sum,fun _ => Nat.zero_le _,h₁,hm,hJ,
    hsmall,hgrid,hspan,hδ,h₂⟩

end Barrier.ShortCut
