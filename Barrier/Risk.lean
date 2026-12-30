import Barrier.Alert

noncomputable section
namespace Barrier.ShortCut
open Finset ErdosAsymptotic.Grid Real Plant
open scoped Classical
variable {V I C : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Rows Factory Restrict
variable (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R l : ℕ} [NeZero (size n k)] {a A η X B g : ℝ}



variable {s t : ℕ} {F : Finset V} {d : ℝ}


def risk (n k U T R l t : ℕ) (d : ℝ) (x : V → Fin (size n k)) :=
  let M := run n k U R S (rows c) (span k U T) 0
  ∃ i ∈ rows (!c), warning M (speed S.fresh R) (S.edge i) (t-l*(100*k)) (t+1) d n x

def riskCost (A a d X B : ℝ) (l : ℕ) :=
  pairCost A l * (20*a*(lengthCost l)^2*161 +
      (2*(lengthCost l)^2+1/d)*(q.R*(5/2*exp (25/2-a*X)+80*X/(16*a*B))))

variable (h : Fits n k U T R) (hA : 0 < A) (hs : Pruned q S A n η X B g)
    (hc : ∀ b, ∀ i ∈ rows b, S.live b i) (hg : 0 ≤ g) (hg' : g ≤ 1)
    (hsmall : 2*((U:ℝ)+T)*g ≤ 1)
    (hf : ∀ b, ∀ i ∈ rows b, |velocity (speed S.fresh R) (S.edge i)-n| ≤ g*n)
include h hA hs hc hg hg' hsmall hf

variable (hr : q.R = (R:ℝ)) (ha : 0 < a) (hd : 20*a < d)
include hr ha hd

theorem risk_bound (ht : t < span k U T) (l : ℕ) :
    pr (risk S rows c n k U T R l t d) ≤
      pr (pack S rows c n k U T R l t a) + riskCost q A a d X B l := by
  let s := t-l*(100*k)
  let P := alert S rows c n k U T R s (t+1) a d
  have hu : t+1 ≤ s+(l+1)*(100*k) := by unfold s;rw [Nat.add_mul];have := h.fine;omega
  have h₀ : 0 < d := by linarith
  have hp : 0 ≤ pairCost A l := by unfold pairCost;positivity
  refine (Arena.union_two (pack S rows c n k U T R l t a) (fun x => ∃ i ∈ rows (!c), P i x)
    ?_).trans (add_le_add le_rfl ?_)
  · rintro x ⟨i,hi,hh⟩
    by_cases he : crowd (run n k U R S (rows c) (span k U T) 0) (S.edge i) (t+1) a n x
    · exact Or.inl ⟨⟨i,hi⟩,he,hh.1⟩
    exact Or.inr ⟨i,hi,hh,he⟩
  refine le_trans (union_bound (I:=rows (!c)) (Q:=P) (fun _ h => h)) ?_
  refine le_trans (sum_le_sum (fun i hi =>
    alert_cost S q rows c h hA hs hc hg hg' hsmall hf hr ha hd
      (by unfold s;omega : s ≤ t+1) ht hu hi)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (fee_bound S q c hs ha h₀ l) hp)
  unfold duo Sign.bill
  simp_rw [mul_sum]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sum_nonneg fun j _ =>
    mul_nonneg hp (mul_nonneg (mul_nonneg ((S.side q.z (!c)).nn i)
      ((S.side q.z c).nn j)) (fee_nn S q ha h₀ i j)))

end Barrier.ShortCut
