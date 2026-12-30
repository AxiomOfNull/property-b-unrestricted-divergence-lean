import Barrier.Identify

noncomputable section
namespace Barrier
open Finset ErdosAsymptotic.Grid Real

namespace Law
variable {X Y : Type} [Fintype X] [Fintype Y]
def image (μ : Law X) (f : X → Y) : Law Y where
  p y := μ.avg fun x => bit (f x = y)
  nn y := μ.nonneg fun _ => bit_nn _
  unit := by
    classical
    rw [← μ.sum univ (fun x y => bit (f x = y))]
    simp [bit]

theorem image_avg (μ : Law X) (f : X → Y) (g : Y → ℝ) :
    (μ.image f).avg g = μ.avg (fun x => g (f x)) := by
  classical
  simp only [avg,image,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (f x) (mem_univ _)]
  · simp [bit]
  · intro y _ h
    rw [bit_neg (Ne.symm h),mul_zero,zero_mul]

end Law

namespace Series
variable {V Y X : Type} [Fintype V] [Fintype X] [Fintype Y] [DecidableEq V]
    (μ : Law X) (E : X → Finset V) (π₀ : Law Y) (J : Y → Finset V)

def observation := (π₀.pair μ).image (fun z => (z.1,E z.2 ∩ J z.1))

theorem observed (f : Y × Finset V → ℝ) :
    (observation μ E π₀ J).avg f = π₀.avg (fun y => μ.avg (fun x => f (y,E x ∩ J y))) := by
  rw [observation,Law.image_avg,Law.pair_avg]

def hit (A : Finset V) := μ.avg (fun x => bit (A ⊆ E x))
def tester (f : Weight Y V) (A : Finset V) :=
  π₀.avg fun y => bit (A ⊆ J y) * f y A

theorem observed_coeff (k : ℕ) (f : Weight Y V) :
    coeff (observation μ E π₀ J) k 1 f =
      ∑ A ∈ (univ : Finset V).powersetCard k, tester π₀ J f A * hit μ E A := by
  have he (x y) : value k 1 f (y,E x ∩ J y) =
      ∑ A ∈ (univ : Finset V).powersetCard k, (bit (A ⊆ J y)*f y A)*bit (A ⊆ E x) := by
    have eq : (E x ∩ J y).powersetCard k =
        ((univ : Finset V).powersetCard k).filter (fun A => A ⊆ E x ∧ A ⊆ J y) := by
      ext A
      simp [mem_powersetCard,subset_inter_iff,and_comm]
    simp only [value,one_pow,one_mul,localSum,eq,sum_filter]
    refine sum_congr rfl fun A _ => ?_
    by_cases h : A ⊆ E x <;> by_cases h' : A ⊆ J y <;> simp [h,h',bit]
  rw [coeff,observed]
  simp only [he,Law.sum,Law.mul,Law.mul',hit,tester]

theorem observed_moment (k : ℕ) :
    moment (observation μ E π₀ J) k =
      ∑ A ∈ (univ : Finset V).powersetCard k, hit π₀ J A * hit μ E A := by
  have h := observed_coeff μ E π₀ J k (fun _ _ => 1)
  unfold coeff value localSum at h
  simpa [moment,card_powersetCard,hit,tester] using h

def SelfBound (a K : ℝ) := (μ.pair μ).avg (fun z => exp (a*Array.common E z)) ≤ K

theorem self_moment {a K : ℝ} (ha : 0 < a) (h : SelfBound μ E a K) (k : ℕ) :
    (∑ A ∈ (univ : Finset V).powersetCard k, hit μ E A ^ 2) ≤ K*(1/a)^k := by
  simp only [sq,← observed_moment]
  rw [moment,observed]
  have h' := h
  unfold SelfBound at h'
  rw [Law.pair_avg] at h'
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h' (by positivity))
  rw [← Law.mul']
  refine Law.mono _ fun x => ?_
  rw [← Law.mul']
  refine Law.mono _ fun y => ?_
  let n := (E x ∩ E y).card
  simp only [inter_comm (E y) (E x)]
  change (n.choose k:ℝ) ≤ exp (a*n) * (1/a)^k
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm a,
    exp_natCast_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity : 0 ≤ a+1) (add_one_le_exp a) n)
  by_cases hk : k ≤ n
  · rw [add_pow]
    have hh := single_le_sum (f := fun i => a^i * (1:ℝ)^(n-i) * n.choose i)
      (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hk))
    simpa [mul_comm] using hh
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hk),Nat.cast_zero,zero_mul]
    positivity

end Series
end Barrier
