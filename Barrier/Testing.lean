import Barrier.Observe
import Barrier.LemmaE

noncomputable section
namespace Barrier.Series
open Finset ErdosAsymptotic.Grid

variable {V Y X : Type} [Fintype V] [Fintype X] [Fintype Y] [DecidableEq V]
    (μ : Law X) (E : X → Finset V) (τ : Law (Finset V)) (π₀ : Law Y) (J : Y → Finset V)

omit [Fintype V] in
theorem order_set (k : ℕ) (S : Finset V) (hs : S.card = k) :
    ∃ w : Tuple V k, (unpack k w).Nodup ∧ (unpack k w).toFinset = S := by
  induction k generalizing S with
  | zero =>
    exact ⟨(),by simp [unpack],by simp [unpack,card_eq_zero.mp hs]⟩
  | succ k ih =>
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨t,ht,he⟩ := ih (S.erase v) (by rw [card_erase_of_mem hv,hs]; omega)
    refine ⟨(t,v),?_,?_⟩
    · rw [unpack,List.nodup_cons]
      exact ⟨fun h => (mem_erase.mp (he ▸ List.mem_toFinset.mpr h : v ∈ S.erase v)).1 rfl,ht⟩
    · rw [unpack,List.toFinset_cons,he,insert_erase hv]

theorem set_error (k : ℕ) :
    (∑ A ∈ (univ : Finset V).powersetCard k, (hit μ E A - hit τ id A)^2) ≤
      Array.error μ E τ k := by
  classical
  let S := (univ : Finset V).powersetCard k
  have h (A : ↥S) := order_set k A.val (mem_powersetCard.mp A.property).2
  choose w hn he using h
  have hw : Function.Injective w := fun a b hh => Subtype.ext
    ((he a).symm.trans ((congrArg (fun t => (unpack k t).toFinset) hh).trans (he b)))
  let G (t : Tuple V k) := bit (unpack k t).Nodup *
    (Array.inclusion μ E k t - Array.inclusion τ id k t)^2
  have hh : ∑ a, G (w a) ≤ ∑ t, G t := by
    rw [← sum_image hw.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => mul_nonneg (bit_nn _) (sq_nonneg _)
  refine le_trans (le_of_eq ?_) hh
  rw [← sum_attach]
  apply sum_congr rfl
  intro A _
  have eq (T : Finset V) : (∀ v ∈ unpack k (w A), v ∈ T) ↔ A.val ⊆ T := by
    rw [← he A]; simp [subset_iff]
  simp only [G,bit_pos (hn A),one_mul,Array.inclusion,hit]
  have ef {U : Type} (F : U → Finset V) :
      Array.occurs F k (w A) = fun x => bit (A.val ⊆ F x) := by
    funext x; simp only [Array.occurs,eq]
  rw [ef,ef]

omit [DecidableEq V] [Fintype V] in
theorem tester_abs (f : Weight Y V) {B : ℝ} (hf : bounded f B) (A : Finset V) :
    |tester π₀ J f A| ≤ hit π₀ J A*B := by
  rw [hit,← Law.mul']
  refine (abs_avg _ _).trans (π₀.mono fun y => ?_)
  rw [abs_mul,abs_of_nonneg (bit_nn _)]
  exact mul_le_mul_of_nonneg_left (hf y A) (bit_nn _)

theorem weighted_error (k : ℕ) (f : Weight Y V) {B : ℝ} (hf : bounded f B) :
    (coeff (observation μ E π₀ J) k 1 f - coeff (observation τ id π₀ J) k 1 f)^2 ≤
      ((∑ A ∈ (univ : Finset V).powersetCard k, hit π₀ J A^2)*B^2) * Array.error μ E τ k := by
  rw [observed_coeff,observed_coeff,← sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul ?_ (set_error μ E τ k)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun A _ => ?_
  rw [← mul_pow,← sq_abs (tester _ _ _ _)]
  exact pow_le_pow_left₀ (abs_nonneg _) (tester_abs π₀ J f hf A) _

theorem cross_moment {a K : ℝ} (ha : 0 < a) (hK : 0 ≤ K) (h₁ : SelfBound μ E a K)
    (h₂ : SelfBound π₀ J a K) (k : ℕ) :
    moment (observation μ E π₀ J) k ≤ K*(1/a)^k := by
  rw [observed_moment]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq (K * _)]
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul (self_moment π₀ J ha h₂ k)
    (self_moment μ E ha h₁ k) (by positivity) (by positivity))

end Barrier.Series
