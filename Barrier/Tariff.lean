import Barrier.DenseCost

noncomputable section
namespace Barrier.ShortCut
open Finset ErdosAsymptotic.Grid Real Plant
open scoped Classical
variable {V I C : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Rows Factory Restrict
variable (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R l : ℕ} [NeZero (size n k)] {a A η X B g : ℝ}

def vol (n k l : ℕ) := (l:ℝ)*(6*n/size n k)
def amp (A : ℝ) (n k U l t : ℕ) := exp (centerCap n k U l t)*(A*sqrt n)
def tariff (A : ℝ) (n k U l t : ℕ) := vol n k l * amp A n k U l t
def tariffRow (A : ℝ) (l : ℕ) (i : I) := scaleCost A l * (S.side q.z c).w i

theorem tariff_paid (h : Fits n k U T R) (hA : 0 < A) (hs : Pruned q S A n η X B g)
    (hc : ∀ i ∈ rows c, S.live c i) (hg : 0 ≤ g) (hsmall : 2*((U:ℝ)+T)*g ≤ 1)
    (hf : ∀ i ∈ rows c, |velocity (speed S.fresh R) (S.edge i)-n| ≤ g*n)
    (hgrid : 2*(∑ v, speed S.fresh R v) ≤ k) (l : ℕ) :
    let M := run n k U R S (rows c) (span k U T) 0
    Paid (rows c) S.edge (fun v => (speed S.fresh R v:ℝ))
      (Plant.base M.time (L:=span k U T)) (density (tariff A n k U l)) (tariffRow S q c A l) n := by
  intro M
  have hd : (0:ℝ) < size n k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hr v : 0 ≤ (speed S.fresh R v:ℝ) := Nat.cast_nonneg _
  have hw i : 0 ≤ tariffRow S q c A l i := mul_nonneg (by unfold scaleCost;positivity)
    ((S.side q.z c).nn _)
  refine gridPaid _ _ _ hd hr (fun i _ => hw i)
    ((window S (rows c) (span k U T) 0 h).mesh ?_) ?_
  · refine le_trans ?_ (mesh_fine S h hgrid)
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  intro i hi t ht
  have hx := close S (rows c) 0 h (show t+1 ≤ span k U T from ht) hg hsmall (S.edge i) (hf _ hi)
  have hy := displacement h (s:=t) (t:=t+1) (l:=1) (by have := h.fine;omega)
  push_cast at hy
  have he : centerCap n k U l t + ∑ v ∈ S.edge i, Rows.delta M (t+1) v ≤ 4+2*(l:ℝ) := by
    unfold centerCap
    linarith only [hy,(abs_le.mp hx).2]
  have hh := scalar_cost (A:=A) l n (size n k) ((S.side q.z c).nn i) zero_le_one le_rfl he
  have ht' : 0 ≤ tariff A n k U l t := by unfold tariff vol amp;positivity
  have hp : pr (fun y => S.edge i ⊆ mask M.time (t+1) y) ≤
      (1/2:ℝ)^(S.edge i).card * exp (∑ v ∈ S.edge i, Rows.delta M (t+1) v) := by
    have eq : (fun y => S.edge i ⊆ mask M.time (t+1) y) =
        (fun y => ∀ v ∈ S.edge i, M.time v (y v) ≤ t+1) := by ext;simp [mask,subset_iff]
    rw [eq,all_pr _ (fun v u => M.time v u ≤ t+1)]
    exact envelope _ _ _ (fun v _ => by unfold Rows.delta;linarith)
  rw [unscale S hA h.pos hs (hc i hi)] at hp
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp ht') hd.le) ?_
  simpa only [tariff,vol,amp,tariffRow,mul_one,mul_assoc] using hh

end Barrier.ShortCut
