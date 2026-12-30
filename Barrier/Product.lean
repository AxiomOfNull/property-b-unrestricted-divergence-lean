import Barrier.Law
import Barrier.Arrays
import EXPERIMENTS.Deletion

noncomputable section
namespace Barrier.Product
open Finset ContactEstimates ErdosAsymptotic.Grid

variable {V : Type} [DecidableEq V] [Fintype V]
def Safe (p : V → ℝ) := ∀ x, 0 ≤ p x ∧ p x ≤ 1/2

theorem factor (p : V → ℝ) (s : Finset V) :
    mass p s = (∏ v ∈ s, p v) * ∏ v ∈ sᶜ, (1-p v) := by
  unfold mass
  rw [← prod_mul_prod_compl s]
  exact congrArg₂ (· * ·) (prod_congr rfl (fun v h => ite_eq_left h))
    (prod_congr rfl (fun v h => ite_eq_right (mem_compl.mp h)))

omit [Fintype V] [DecidableEq V] in
theorem bound (p : V → ℝ) (h : Safe p) (x : V) : p x ≤ 1 :=
  (h x).2.trans (by norm_num)

def independent (p : V → ℝ) (hp : Safe p) : Law (Finset V) where
  p := mass p
  nn s := by
    unfold mass
    refine prod_nonneg fun v _ => ?_
    split
    · exact (hp _).1
    · exact sub_nonneg.mpr (bound p hp _)
  unit := by
    simp_rw [factor]
    rw [← Fintype.prod_add p (fun v => 1-p v)]
    simp

theorem moment (p : V → ℝ) (hp : Safe p) (S : Finset V) :
    (independent p hp).avg (fun t => bit (S ⊆ t)) = ∏ v ∈ S, p v := by
  let f (v) := p v
  let g (v) := if v ∈ S then 0 else 1-p v
  have e (t : Finset V) :
      (independent p hp).p t * bit (S ⊆ t) = (∏ v ∈ t, f v) * ∏ v ∈ tᶜ, g v := by
    change mass p t * _ = _
    by_cases h : S ⊆ t
    · rw [factor,bit_pos h,mul_one]
      exact congrArg (fun x => (∏ v ∈ t, p v) * x) (prod_congr rfl
        fun v hv => (ite_eq_right (fun hs : v ∈ S => (mem_compl.mp hv) (h hs))).symm)
    · obtain ⟨v,hv,ht⟩ := not_subset.mp h
      rw [bit_neg h,mul_zero,prod_eq_zero (mem_compl.mpr ht) (show g v = 0 by simp [g,hv]),mul_zero]
  unfold Law.avg
  simp_rw [e]
  rw [← Fintype.prod_add,← prod_mul_prod_compl S]
  have h : ∏ v ∈ Sᶜ, (f v + g v) = 1 :=
    prod_eq_one fun v hv => by simp [f,g,mem_compl.mp hv]
  rw [h,mul_one]
  exact prod_congr rfl fun v hv => by simp [f,g,hv]

variable {R : Type} [Fintype R] (ν : Law R) (E : R → Finset V)

def missed (s : Finset V) (i : R) := bit (Disjoint s (E i))
def rate (s : Finset V) := 1 - ν.avg (missed E s)
def marg (v : V) := ν.avg fun i => bit (v ∈ E i)
def light (d : ℝ) (i : R) := (E i).filter (fun v => marg ν E v ≤ d)
def unique (d : ℝ) (s : Finset V) (i : R) :=
  ∑ v ∈ light ν E d i, bit (s ∩ E i = {v})
def score (d : ℝ) (s : Finset V) := ν.avg (unique ν E d s)
def statistic (d : ℝ) (k : ℕ) (s : Finset V) := score ν E d s * rate ν E s ^ k

omit [Fintype V] [DecidableEq V] in
theorem unit_interval (s : Finset V) :
    0 ≤ rate ν E s ∧ rate ν E s ≤ 1 := by
  have h : ν.avg (missed E s) ≤ 1 := (ν.mono (g := fun _ => 1)
    fun i => by unfold missed bit; split <;> norm_num).trans_eq (ν.const _)
  exact ⟨sub_nonneg.mpr h, sub_le_self _ (ν.nonneg fun i => bit_nn _)⟩

omit [Fintype V] in
theorem rise (s : Finset V) (v : V) :
    rate ν E (insert v s) ≤ rate ν E s + marg ν E v := by
  have h : ν.avg (missed E s) ≤ ν.avg (missed E (insert v s)) + marg ν E v := by
    unfold marg
    rw [← Law.add]
    refine ν.mono fun i => ?_
    by_cases hv : v ∈ E i
    · rw [bit_pos hv]
      exact le_add_of_nonneg_of_le (bit_nn _) (by unfold missed bit; split <;> norm_num)
    · rw [bit_neg hv,add_zero]
      simp only [missed,disjoint_insert_left,hv,not_false_eq_true,true_and,le_refl]
  unfold rate
  linarith

theorem power_rise {x y d : ℝ} (k : ℕ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hd : 0 ≤ d) (h : x ≤ y+d) :
    x^k ≤ y^k + k*d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ]
    have h₁ := mul_le_mul_of_nonneg_right ih hx
    have h₂ := mul_le_mul_of_nonneg_left h (pow_nonneg hy k)
    have h₃ := mul_le_mul_of_nonneg_left hx' (by positivity : 0 ≤ (k:ℝ)*d)
    have h₄ := mul_le_mul_of_nonneg_right (pow_le_one₀ hy hy' (n := k)) hd
    linarith

end Barrier.Product
