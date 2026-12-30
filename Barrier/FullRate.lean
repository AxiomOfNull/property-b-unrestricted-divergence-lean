import Barrier.Shifted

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



def line (k U i : ℕ) := fun c => idx (cut k U) c i

theorem line_sum {i : ℕ} (h : i ≤ cut k U) :
    line k U i true + line k U i false = 2*cut k U := by
  simp only [line,idx,Bool.false_eq_true,ite_true,ite_false];omega

theorem line_inside {b m j i : ℕ} (hk : 0 < k) (hu : b+4*m < U) (ht : b+(j+1) ≤ T)
    (hi : i < 100*k*b) (c : Bool) :
    4*m*(100*k) < line k U i c ∧ line k U i c+(j+1)*(100*k) ≤ span k U T := by
  have hh := Nat.mul_lt_mul_of_pos_left hu (by positivity : 0 < 100*k)
  have h₁ := Nat.mul_le_mul_left (100*k) ht
  rw [Nat.mul_add,Nat.mul_comm (100*k) (4*m)] at hh
  rw [Nat.mul_add,Nat.mul_comm (100*k) (j+1)] at h₁
  unfold line idx cut span
  rw [Nat.mul_add]
  split <;> omega

def Outside (n k U T R m J j b : ℕ) [NeZero (size n k)]
    (h : Fits n k U T R) (d : ℝ) : Prop :=
  ∀ i < 100*k*b, ∀ hsum : line k U i true + line k U i false = 2*cut k U,
    remainder S rows h (line k U i) hsum (fun _ => 0) m J j d ≤ 1/8

theorem full_rate (h : Fits n k U T R) (hA : 0 < A) (hs : Pruned q S A n η X B g)
    (hc : ∀ b, ∀ i ∈ rows b, S.live b i) (hg : 0 ≤ g) (hg' : g ≤ 1)
    (hsmall : 2*((U:ℝ)+T)*g ≤ 1)
    (hf : ∀ b, ∀ i ∈ rows b, |velocity (speed S.fresh R) (S.edge i)-n| ≤ g*n)
    (hgrid : 2*(∑ v, speed S.fresh R v) ≤ k)
    (hr : q.R = (R:ℝ)) (ha : 0 < a) (hd : 20*a < d)
    (ht : 2 ≤ a*n) {b m J j : ℕ} (hm : 100 ≤ m) (hb : 0 < b)
    (hu : b+4*m < U) (hev : b+(j+1)+m ≤ T)
    (hw : 4*(factor a B * scaleCost A (5*m)) ≤ (b:ℝ)*(5*m:ℕ)*a)
    (hcost : riskCost q A a d X B (5*m) ≤ 1/16) (ho : Outside S rows n k U T R m J j b h d) :
    ∃ (hi : Bool → ℕ) (sum : hi true + hi false = 2*cut k U),
      (∀ c, hi c+(j+1)*(100*k) ≤ span k U T) ∧
      failureRate S rows h hi sum (fun _ => 0) m J j ≤ 1/2 := by
  have h₀ : b < U := by omega
  obtain ⟨i,hi,hp⟩ := choose_shifted S q rows h hA hs hc hg hsmall hf hgrid ha ht
    (by omega : 0 < 5*m) hb h₀ (m:=m) (by omega) hw
  have hsum := line_sum (k:=k) (U:=U) (i:=i) (hi.le.trans (Nat.mul_le_mul_left _ h₀.le))
  have ht' := line_inside h.fine hu (T:=T) (j:=j) (by omega) hi
  have hb' := Nat.mul_le_mul_left (100*k) (by omega : b+m ≤ T)
  rw [Nat.mul_add,Nat.mul_comm (100*k) m] at hb'
  have hu' (c) : line k U i c + m*(100*k) ≤ span k U T := by
    unfold line idx cut span
    rw [Nat.mul_add]
    split <;> omega
  have hr' (c) := risk_bound S q rows c h hA hs hc hg hg' hsmall hf hr ha hd
    (t:=line k U i c+m*(100*k)-1) (by have := ht' c;have := hu' c;omega) (5*m)
  refine ⟨line k U i,hsum,fun c => (ht' c).2,
    (split_rate S rows h _ hsum _ m J j (fun c => (ht' c).1) d).trans ?_⟩
  rw [Fintype.sum_bool]
  have hii : i ≤ cut k U := hi.le.trans (Nat.mul_le_mul_left _ h₀.le)
  have he (c) : idx (cut k U + m*(100*k)) c i = line k U i c + m*(100*k) := by
    unfold line idx
    split <;> omega
  rw [he true,he false] at hp
  linarith only [ho i hi hsum,hr' true,hr' false,hcost,hp]

end Barrier.ShortCut
