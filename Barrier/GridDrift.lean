import Barrier.Frontier

noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Real Restrict
variable {n k U T R : ℕ} [NeZero (size n k)] (S : Board V I)
    (rows : Finset I) (limit : ℕ)

def trend (n k U t : ℕ) : ℝ := -2*(U:ℝ)/n+2*(t:ℝ)/size n k

theorem drift (h : Fits n k U T R) {t : ℕ} (ht : t ≤ span k U T) (F : Finset V) :
    (∑ v ∈ F, delta (run n k U R S rows (span k U T) limit) t v) =
      trend n k U t * velocity (speed S.fresh R) F := by
  rw [velocity,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have he := Profile.through _ (profile S rows (span k U T) limit h)
    (window S rows (span k U T) limit h).band ht v
  unfold delta trend
  unfold prefixProb at he
  rw [he]
  simp

theorem trend_end (h : Fits n k U T R) :
    trend n k U (span k U T) * n = 2*(T:ℝ) := by
  have hk : (0:ℝ) < k := by exact_mod_cast h.fine
  have hn : (0:ℝ) < n := by exact_mod_cast h.pos
  unfold trend span size
  push_cast;field_simp;ring

theorem trend_mono {s t : ℕ} (h : s ≤ t) : trend n k U s ≤ trend n k U t := by
  unfold trend;gcongr

theorem trend_size (h : Fits n k U T R) {t : ℕ} (ht : t ≤ span k U T) :
    |trend n k U t| * n ≤ 2*((U:ℝ)+T) := by
  have hn : (0:ℝ) < n := by exact_mod_cast h.pos
  rw [← abs_of_pos hn,← abs_mul,abs_le]
  have hl := mul_le_mul_of_nonneg_right (trend_mono (n:=n) (U:=U) (Nat.zero_le t) (k:=k)) hn.le
  have hu := mul_le_mul_of_nonneg_right (trend_mono (n:=n) (U:=U) (k:=k) ht) hn.le
  rw [trend_end h] at hu
  have he : trend n k U 0 * n = -2*(U:ℝ) := by simp [trend,hn.ne']
  rw [he] at hl
  constructor <;> linarith

theorem close (h : Fits n k U T R) {t : ℕ} (ht : t ≤ span k U T) {g : ℝ}
    (hg : 0 ≤ g) (hsmall : 2*((U:ℝ)+T)*g ≤ 1) (F : Finset V)
    (hf : |velocity (speed S.fresh R) F-n| ≤ g*n) :
    |(∑ v ∈ F, delta (run n k U R S rows (span k U T) limit) t v)
      - trend n k U t * n| ≤ 1 := by
  rw [drift S rows limit h ht,← mul_sub,abs_mul]
  refine le_trans (mul_le_mul_of_nonneg_left hf (abs_nonneg _)) ?_
  rw [mul_comm g,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (trend_size h ht) hg).trans hsmall

def centerCap (n k U l t : ℕ) := -(trend n k U t * n) + 1 + 2*(l:ℝ)

theorem displacement (h : Fits n k U T R) {s t l : ℕ} (ht : t ≤ s + l*(100*k)) :
    trend n k U t * n ≤ trend n k U s * n + 2*(l:ℝ) := by
  have hk : (0:ℝ) < k := by exact_mod_cast h.fine
  have hn : (0:ℝ) < n := by exact_mod_cast h.pos
  refine (mul_le_mul_of_nonneg_right (trend_mono ht) hn.le).trans_eq ?_
  unfold trend size
  push_cast;field_simp;ring

theorem center_bound (h : Fits n k U T R) {l : ℕ} (t : Fin (span k U T)) (j : Fin l)
    {g : ℝ} (hg : 0 ≤ g) (hsmall : 2*((U:ℝ)+T)*g ≤ 1) (F : Finset V)
    (hf : |velocity (speed S.fresh R) F-n| ≤ g*n) :
    -(∑ v ∈ F, delta (run n k U R S rows (span k U T) limit) (back (100*k) t j) v) ≤
      centerCap n k U l t.val := by
  have ht : t.val ≤ back (100*k) t j + l*(100*k) := by
    have hh := Nat.mul_le_mul_right (100*k) (show j.val+1 ≤ l from j.isLt)
    unfold back;omega
  have he := close S rows limit h ((Nat.sub_le _ _).trans t.isLt.le) hg hsmall F hf
    (t:=back (100*k) t j)
  unfold centerCap
  linarith only [(abs_le.mp he).1,displacement h ht]

end Barrier.Factory
