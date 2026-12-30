import Barrier.Crowd

noncomputable section
namespace Barrier.ShortCut
open Finset ErdosAsymptotic.Grid Real Plant
open scoped Classical
variable {V I C : Type} [DecidableEq V] [Fintype V] [Fintype C]

open Rows
variable {D L t s : ℕ} [NeZero D] (M : System V (Fin D) I) {a n : ℝ}

theorem above_cost (F : Finset V) (s : ℕ) :
    pr (above M F s) ≤ (1/2:ℝ)^F.card * exp (-(∑ v ∈ F, Rows.delta M s v)) := by
  unfold above
  rw [all_pr F (fun v u => s < M.time v u),← sum_neg_distrib]
  apply envelope
  intro v _
  have h := pr_split (fun _ : Fin D => True) (fun u => M.time v u ≤ s)
  simp only [true_and,not_le,show pr (fun _ : Fin D => True) = 1 by simp [pr,bit]] at h
  unfold Rows.delta
  linarith only [h]

variable (G : C → Finset V) (w : C → ℝ)
def dense (s t : ℕ) (a n : ℝ) (x : V → Fin D) :=
  ∃ i, crowd M (G i) t a n x ∧ above M (G i) s x

theorem dense_cost {b r : V → ℕ} (h : Window M b r 0 L) (ht : t ≤ L)
    (hn : 0 < n) (ha : 0 < a) (hf : ∀ i, ((G i).card:ℝ) ≤ n) {Q : ℝ}
    (hp : ∀ i, pr (above M (G i) s) ≤ Q*w i) :
    a/3 * pr (dense M G s t a n) ≤ Q * E (fun x =>
      pressure M.rows M.edge w (centers M G) a n (mask M.time t x)) := by
  have hu : pr (dense M G s t a n) ≤
      ∑ i, pr (fun x => crowd M (G i) t a n x ∧ above M (G i) s x) := by
    refine union_bound (I:=univ) (Q:=fun i x =>
      crowd M (G i) t a n x ∧ above M (G i) s x) ?_
    rintro x ⟨i,hi⟩
    exact ⟨i,mem_univ _,hi⟩
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ a/3)).trans ?_
  change _ ≤ Q * E (fun x => ∑ i, w i * bit (realized M (G i) t a n x))
  rw [E_sum univ (fun x i => w i*bit (realized M (G i) t a n x)),mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [separate_crowd,← mul_assoc,exp_mul]
  change _ ≤ Q * (w i*pr (realized M (G i) t a n))
  rw [← mul_assoc Q, mul_comm (Q*w i)]
  exact mul_le_mul (redraw_price M (G i) h ht hn ha (hf i)) (hp i) (pr_nn _) (pr_nn _)

end Barrier.ShortCut
