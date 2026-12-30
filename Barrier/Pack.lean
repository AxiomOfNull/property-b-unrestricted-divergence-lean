import Barrier.Tariff

noncomputable section
namespace Barrier.ShortCut
open Finset ErdosAsymptotic.Grid Real Plant
open scoped Classical
variable {V I C : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Rows Factory Restrict
variable (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R l : ℕ} [NeZero (size n k)] {a A η X B g : ℝ}


def pack (n k U T R l t : ℕ) (a : ℝ) :=
  dense (run n k U R S (rows c) (span k U T) 0) (center S (rows (!c)))
    (t-l*(100*k)) (t+1) a n

variable (h : Fits n k U T R) (hA : 0 < A) (hs : Pruned q S A n η X B g)
    (hc : ∀ b, ∀ i ∈ rows b, S.live b i) (hg : 0 ≤ g) (hsmall : 2*((U:ℝ)+T)*g ≤ 1)
    (hf : ∀ b, ∀ i ∈ rows b, |velocity (speed S.fresh R) (S.edge i)-n| ≤ g*n)
    (hgrid : 2*(∑ v, speed S.fresh R v) ≤ k)
    (ha : 0 < a) (hl : 0 < l)
include h hA hs hc hg hsmall hf ha

def heat (n k U T R t : ℕ) (a : ℝ) :=
  let M := run n k U R S (rows c) (span k U T) 0
  E (fun x => pressure (rows c) S.edge (fun i : ↥(rows (!c)) => (S.side q.z (!c)).w i)
    (projected S (rows (!c))) a n (mask M.time (t+1) x))

theorem pack_cost {t : ℕ} (ht : t < span k U T) (l : ℕ) :
    vol n k l * (a/3 * pr (pack S rows c n k U T R l t a)) ≤
      tariff A n k U l t * heat S q rows c n k U T R t a := by
  let M := run n k U R S (rows c) (span k U T) 0
  let F := rows (!c)
  let w := fun i : ↥F => (S.side q.z (!c)).w i
  have hn : 0 < (n:ℝ) := by exact_mod_cast h.pos
  have hz (i : ↥F) : ((center S F i).card:ℝ) ≤ n := hs.scale.size ▸ hs.reduced.sound.size i.val
  unfold tariff
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (dense_cost M (center S F) w (s:=t-l*(100*k))
    (window S _ _ _ h) ht hn ha hz ?_) (by unfold vol;positivity)
  intro i
  let s := t-l*(100*k)
  have he : -(∑ v ∈ S.edge i, Rows.delta M s v) ≤ centerCap n k U l t := by
    have h₀ := close S (rows c) 0 h (t:=s) ((Nat.sub_le _ _).trans ht.le) hg hsmall
      (S.edge i) (hf (!c) _ i.property)
    have hd := displacement h (s:=s) (t:=t) (l:=l) (by unfold s;omega)
    unfold centerCap
    linarith only [hd,(abs_le.mp h₀).1]
  refine (above_cost M (S.edge i) s).trans ?_
  rw [unscale S hA h.pos hs (hc (!c) _ i.property)]
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
    (mul_nonneg (by positivity) ((S.side q.z (!c)).nn i))) ?_
  unfold amp w
  exact le_of_eq (by ring)

end Barrier.ShortCut
