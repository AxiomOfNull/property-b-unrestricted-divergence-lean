import Barrier.Statistic

noncomputable section
namespace Barrier.Product
open Finset Real Series ErdosAsymptotic.Grid
variable {V R : Type} [Fintype V] [DecidableEq V] [Fintype R]
    (σ : Law (Finset V)) (ν : Law R) (E : R → Finset V)

def supported (s : Finset V) (v : V) := ∃ i, 0 < ν.p i ∧ s ∩ E i = {v}
def yieldCount (s : Finset V) := ∑ v, bit (supported ν E s v)
def heavy (d : ℝ) := univ.filter fun v => d < marg ν E v
def loss (d : ℝ) (s : Finset V) := ∑ v ∈ heavy ν E d, bit (v ∈ s)

omit [Fintype V] in
theorem label_bound (s : Finset V) (v : V) :
    bit (supported ν E s v) ≤ bit (v ∈ s) := by
  by_cases h : supported ν E s v
  · rw [bit_pos h]
    obtain ⟨i,_,he⟩ := h
    have hv : v ∈ s := (mem_inter.mp (he.symm ▸ mem_singleton_self v : v ∈ s ∩ E i)).1
    rw [bit_pos hv]
  rw [bit_neg h]; exact bit_nn _

theorem sum_marg {n : ℝ} (hs : ∀ i, ((E i).card:ℝ) ≤ n) :
    ∑ v, marg ν E v ≤ n := Array.marginal_sum ν E hs

theorem heavy_bound (d : ℝ) {n : ℝ} (hs : ∀ i, ((E i).card:ℝ) ≤ n) :
    ((heavy ν E d).card:ℝ)*d ≤ n := by
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum (g := marg ν E) fun v hv => ((mem_filter.mp hv).2).le).trans ?_
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ =>
    ν.nonneg fun _ => bit_nn _).trans (sum_marg ν E hs)

theorem sq_marg {a K : ℝ} (ha : 0 < a) (h : SelfBound σ id a K) :
    ∑ v, Array.marginal σ id v ^ 2 ≤ K/a := by
  have he (v) : Array.marginal σ id v ^ 2 =
      (σ.pair σ).avg (fun z => bit (v ∈ z.1 ∩ z.2)) := by
    simp only [mem_inter,Array.bit_and,Law.pair_avg,Law.mul,Law.mul',sq,Array.marginal]
    rfl
  simp_rw [he]
  rw [← Law.sum (σ.pair σ) univ (fun z v => bit (v ∈ z.1 ∩ z.2)),le_div_iff₀ ha,mul_comm,
    ← Law.mul]
  refine (Law.mono _ fun z => ?_).trans h
  rw [Array.sum_member]
  exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)

theorem expected_size (T : Finset V) {a K : ℝ} (ha : 0 < a) (h : SelfBound σ id a K) :
    (σ.avg (fun s => ∑ v ∈ T, bit (v ∈ s))) ^ 2 ≤ (T.card:ℝ)*(K/a) := by
  rw [Law.sum σ T (fun s v => bit (v ∈ s))]
  have hcs := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (Array.marginal σ id)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hcs
  refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
    (sq_marg σ ha h)

theorem loss_bound {a K c n : ℝ} (ha : 0 < a) (hK : 0 < K)
    (h : SelfBound σ id a K) (hc : 0 < c) (hn : 0 < n)
    (hs : ∀ i, ((E i).card:ℝ) ≤ n) :
    σ.avg (loss ν E ((K/a)/(c^2*n))) ≤ c*n := by
  let d := (K/a)/(c^2*n)
  have hd := heavy_bound ν E d hs
  have he := expected_size σ (heavy ν E d) ha h
  apply le_of_sq_le_sq _ (by positivity)
  refine he.trans ?_
  apply le_of_mul_le_mul_left _ (show 0 < d by unfold d; positivity)
  rw [← mul_assoc, mul_comm d]
  refine (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ K/a)).trans_eq ?_
  unfold d
  field_simp

theorem charging {W : ℝ} (hw : 0 < W) (hν : ∀ i, 0 < ν.p i → 1 ≤ W*ν.p i)
    (s : Finset V) (d : ℝ) :
    yieldCount ν E s ≤ W*score ν E d s + loss ν E d s := by
  have he (i) : unique ν E d s i = ∑ v,
      if marg ν E v ≤ d then bit (s ∩ E i = {v}) else 0 := by
    rw [unique,light,sum_filter]
    refine sum_subset (subset_univ _) fun v _ hv => ?_
    split
    · exact bit_neg fun h => hv (mem_inter.mp
        (h.symm ▸ mem_singleton_self v : v ∈ s ∩ E i)).2
    · exact rfl
  unfold score
  rw [show unique ν E d s = _ from funext he]
  simp only [Law.sum]
  unfold loss yieldCount heavy
  rw [sum_filter,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro v _
  by_cases hd : marg ν E v ≤ d
  · simp only [hd,ite_true,not_lt.mpr hd,ite_false,add_zero]
    by_cases h : supported ν E s v
    · rw [bit_pos h]
      obtain ⟨i,hi,he⟩ := h
      refine (hν i hi).trans (mul_le_mul_of_nonneg_left ?_ hw.le)
      refine le_trans ?_ (single_le_sum (f := fun i => ν.p i*bit (s ∩ E i = {v}))
        (fun _ _ => mul_nonneg (ν.nn _) (bit_nn _)) (mem_univ i))
      rw [bit_pos he,mul_one]
    · rw [bit_neg h]
      exact mul_nonneg hw.le (Law.nonneg _ fun _ => bit_nn _)
  · simpa only [hd,ite_false,lt_of_not_ge hd,ite_true,Law.const,mul_zero,zero_add] using
      (label_bound ν E s v)

end Barrier.Product
