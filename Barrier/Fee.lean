import Barrier.Distance

noncomputable section
namespace Barrier.Plant
open Finset ErdosAsymptotic.Grid
variable {V U R : Type} [Fintype V] [DecidableEq V] [Fintype U] [Nonempty U]
    (T : Finset R) (A : R → Finset V) (r : V → ℝ)

def price (b : ℝ) (S : Finset V) (i : R) :=
  loss r (pin (A i) (curve T A (dist A r (A i)) b)) S
def countPrice (S : Finset V) (i : R) :=
  loss r (pin (A i) (curve T A (fun _ => 1) 1)) S

omit [Fintype V] in
theorem dnn (hr : ∀ v, 0 ≤ r v) (P : Finset V) (i : R) :
    0 ≤ dist A r P i := sum_nonneg fun v _ => hr v

theorem pnn (hr : ∀ v, 0 ≤ r v) {b : ℝ} (hb : 0 < b) (S : Finset V) (i : R) :
    0 ≤ price T A r b S i := loss_nn hr (fun _ _ h =>
      (curve_good T A (dnn A r hr (A i)) hb).1 (union_subset_union h Subset.rfl)) _

theorem cnn (hr : ∀ v, 0 ≤ r v) (S : Finset V) (i : R) :
    0 ≤ countPrice T A r S i := loss_nn hr (fun _ _ h =>
      (curve_good T A (fun _ => zero_le_one) one_pos).1 (union_subset_union h Subset.rfl)) _

theorem cap (hr : ∀ v, 0 ≤ r v) {b : ℝ} (hb : 0 < b) {S : Finset V} {i : R}
    (h : i ∈ ready T A S) :
    b / (b + load T A (dist A r (A i)) S)^2 *
      (∑ j ∈ ready T A S, dist A r (A i) j ^ 2) ≤ price T A r b S i := by
  simpa only [sq,price] using drop T A r (A i) hr (dnn A r hr (A i)) hb (mem_filter.mp h).2

theorem scale (hr : ∀ v, 0 ≤ r v) {b : ℝ} (hb : 0 < b) {S : Finset V} {i : R}
    (h : i ∈ ready T A S) :
    b * (load T A (dist A r (A i)) S / (b + load T A (dist A r (A i)) S))^2 ≤
      (ready T A S).card * price T A r b S i := by
  have hh := sum_mul_sq_le_sq_mul_sq (ready T A S) (fun _ => (1:ℝ)) (dist A r (A i))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
  rw [div_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cap T A r hr hb h) (by positivity))
  rw [mul_left_comm (Nat.cast _)]
  unfold load
  convert mul_le_mul_of_nonneg_left hh (show 0 ≤ b / (b+∑ j ∈ ready T A S, dist A r (A i) j)^2
    from by positivity) using 1
  ring

end Barrier.Plant
