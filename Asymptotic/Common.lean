module
public import Asymptotic.PairCount

@[expose] public section
noncomputable section
namespace ErdosAsymptotic.Grid
open Finset Late Distance
variable {α β ι Ω Δ : Type*} {w : ℕ}

def joint [Fintype Ω] [Fintype Δ] (A : Ω → Δ → Prop) :=
  E fun t => E fun z => bit (A t z)

theorem joint_union [Fintype Ω] [Fintype Δ] {A : Ω → Δ → Prop} {J : Finset ι}
    {Q : ι → Ω → Δ → Prop} (h : ∀ t z, A t z → ∃ i ∈ J, Q i t z) :
    joint A ≤ ∑ i ∈ J, joint (Q i) := by
  unfold joint
  rw [← E_sum J (fun t i => E fun z => bit (Q i t z))]
  exact E_mono fun t => union_bound (h t)

theorem joint_mono [Fintype Ω] [Fintype Δ] {A B : Ω → Δ → Prop}
    (h : ∀ t z, A t z → B t z) : joint A ≤ joint B :=
  E_mono fun t => E_mono fun z => bit_le (h t z)

theorem joint_or [Fintype Ω] [Fintype Δ] (A B : Ω → Δ → Prop) :
    joint (fun t z => A t z ∨ B t z) ≤ joint A + joint B := by
  unfold joint
  rw [← E_add]
  apply E_mono
  intro t
  rw [← E_add]
  apply E_mono
  intro z
  unfold bit
  split_ifs <;> norm_num
  tauto

variable [Fintype α] [DecidableEq α] [NeZero w] [Fintype β] [DecidableEq β]

theorem high_mark (p : α) {d : ℕ} (hd : d ≤ w) :
    E (fun t : α → Fin w => bit (d < tick (t p))) = 1 - (d:ℝ)/w := by
  rw [← show E (fun t : α → Fin w => bit (∀ x ∈ ({p} : Finset α), tick (t x) ≤ d)) =
    (d:ℝ)/w by rw [all_by _ _ hd,card_singleton,pow_one]]
  rw [← E_const (Ω := α → Fin w) 1, ← E_sub]
  apply congrArg E
  funext t
  by_cases h : d < tick (t p)
  · simp [bit,h,h.not_ge]
  · simp [bit,h,le_of_not_gt h]

/-- A slot lands on a tail omitting the specified common point.
Test either the tail itself or the entire common set for low count. -/
def missed (J : Finset ι) (U : ι → Finset α) (L : ι → β)
    (F : ι → Finset α) (c d : ℕ) (x : β) (p : α)
    (t : α → Fin w) (σ : Equiv.Perm β) : Prop :=
  d < tick (t p) ∧ ∃ i ∈ J, p ∉ U i ∧ σ x = L i ∧ low t c 1 (F i)

theorem missed_le (J : Finset ι) (U : ι → Finset α) (L : ι → β)
    (F : ι → Finset α) (c : ℕ) {d : ℕ} (hd : d ≤ w) (x : β) (p : α)
    {B : ℝ} (test : ∀ i ∈ J, E (fun t : α → Fin w => bit (low t c 1 (F i))) ≤ B)
    {H : ℝ} (cap : (Fintype.card β : ℝ) ≤ H * B) :
    joint (missed (w := w) J U L F c d x p) ≤
      (1 - (d:ℝ)/w) * B / Fintype.card β * min H ((J.filter fun i => p ∉ U i).card:ℝ) := by
  have : Nonempty β := ⟨x⟩
  have hk : (0:ℝ) < Fintype.card β := by positivity
  have high := high_mark p hd
  have hδ : 0 ≤ 1 - (d:ℝ)/w := high ▸ E_nn fun _ => bit_nn _
  rcases le_total H ((J.filter fun i => p ∉ U i).card:ℝ) with h|h
  · rw [min_eq_left h]
    refine le_trans (b := 1-(d:ℝ)/w) ?_ ?_
    · rw [← high]
      refine E_mono fun t => ?_
      exact (E_mono (fun σ => bit_le (show missed J U L F c d x p t σ →
        d < tick (t p) from And.left))).trans_eq (E_const _)
    · rw [div_mul_eq_mul_div, le_div_iff₀ hk]
      nlinarith [mul_le_mul_of_nonneg_left cap hδ]
  rw [min_eq_right h]
  let D := J.filter fun i => p ∉ U i
  let Q (i : ι) (t : α → Fin w) (σ : Equiv.Perm β) :=
    (low t c 1 (F i) ∧ d < tick (t p)) ∧ σ x = L i
  refine le_trans (joint_union (Q := Q) (J := D) ?_) ?_
  · rintro t σ ⟨hm,i,hi,hp,he,hl⟩
    exact ⟨i,mem_filter.mpr ⟨hi,hp⟩,⟨hl,hm⟩,he⟩
  · rw [mul_comm _ ((J.filter _).card:ℝ),← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun i hi => ?_
    have hq := opposite (fun t : α → Fin w => low t c 1 (F i))
      (fun t => d < tick (t p)) (low_antitone _ _ _)
      (fun _ _ h hh => hh.trans_le (Nat.succ_le_succ (h p)))
    rw [high] at hq
    unfold joint Q
    simp_rw [bit_and (low _ _ _ _ ∧ _), E_left, E_perm_one]
    rw [E_right, ← mul_div_assoc, mul_one, mul_comm _ B]
    exact div_le_div_of_nonneg_right (hq.trans
      (mul_le_mul_of_nonneg_right (test i (mem_filter.mp hi).1) hδ)) hk.le

variable (I : Finset ι) (U : ι → Finset α) (S : Finset α)
def common := S.filter fun p =>
  count I U S ≤ 2 * uses (I.filter fun i => U i ⊆ S) U p

omit [Fintype α] in
theorem fee_nn (H : ℝ) (hh : 0 ≤ H) (p : α) :
    0 ≤ omitFee H (count I U S) (count I U (S.erase p)) := by
  have h := count_nn I U (S.erase p)
  have he := sub_nonneg.mpr (count_mono I U (erase_subset p S))
  unfold omitFee
  split
  · exact le_min hh h
  · exact div_nonneg (mul_nonneg hh he) (count_nn I U S)

theorem sum_missed (L : ι → β) (F : ι → Finset α) (c : ℕ)
    {d : ℕ} (hd : d ≤ w) (x : β) {B : ℝ} (hb : 0 ≤ B)
    (test : ∀ i ∈ I.filter (fun i => U i ⊆ S),
      E (fun t : α → Fin w => bit (low t c 1 (F i))) ≤ B)
    {H : ℝ} (hh : 0 ≤ H) (hc : H ≤ count I U S) (cap : (Fintype.card β : ℝ) ≤ H*B) :
    let J := I.filter fun i => U i ⊆ S
    joint (fun (t : α → Fin w) σ => ∃ p ∈ common I U S, missed J U L F c d x p t σ) ≤
      (1-(d:ℝ)/w) * B / Fintype.card β * omission I U H S := by
  intro J
  have hδ : 0 ≤ 1 - (d:ℝ)/w := sub_nonneg.mpr
    ((div_le_one (Nat.cast_pos.mpr (NeZero.pos w))).mpr (by exact_mod_cast hd))
  unfold omission
  rw [ite_eq_left hc,mul_sum]
  refine (joint_union (J := common I U S) (Q := missed J U L F c d x)
    (fun _ _ h => h)).trans ?_
  have sub : common I U S ⊆ S := fun _ h => (mem_filter.mp h).1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (fun p _ _ => mul_nonneg (by positivity) (fee_nn I U S H hh p)))
  apply sum_le_sum
  intro p hp
  have hu := (mem_filter.mp hp).2
  have he := erased_plus_uses I U S p
  have hsmall : 2 * count I U (S.erase p) ≤ count I U S := by linarith
  rw [omitFee,ite_eq_left hsmall,count_erase,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact missed_le J U L F c hd x p test cap

omit [Fintype α] in
theorem omission_nn {H : ℝ} (hh : 0 ≤ H) : 0 ≤ omission I U H S := by
  unfold omission
  split
  · exact sum_nonneg fun p _ => fee_nn I U S H hh p
  · exact le_rfl

omit [Fintype α] in
theorem common_size {k : ℝ} (width : ∀ i ∈ I, ((U i).card : ℝ) = k-1)
    {H : ℝ} (hh : 0 < H) (hc : H ≤ count I U S) :
    ((common I U S).card : ℝ) ≤ 2*k ∧
      H * (k-1-(common I U S).card) ≤ omission I U H S := by
  let J := I.filter fun i => U i ⊆ S
  let C := count I U S
  have hC : 0 < C := hh.trans_le hc
  have he : ∑ p ∈ S, uses J U p = C * (k-1) := by
    unfold uses
    rw [sum_comm]
    have h (i : ι) (hi : i ∈ J) :
        (∑ p ∈ S, if p ∈ U i then (1:ℝ) else 0) = k-1 := by
      have hs : S.filter (fun p => p ∈ U i) = U i := by
        ext p
        rw [mem_filter]
        exact and_iff_right_of_imp fun hp => (mem_filter.mp hi).2 hp
      rw [← sum_filter,hs,sum_const,nsmul_eq_mul,mul_one,width i (mem_filter.mp hi).1]
    rw [sum_congr rfl h,sum_const,nsmul_eq_mul]
    rfl
  constructor
  · apply le_of_mul_le_mul_right _ hC
    have h : ((common I U S).card : ℝ) * C ≤ 2 * ∑ p ∈ S, uses J U p := by
      rw [← nsmul_eq_mul, ← sum_const, mul_sum]
      refine le_trans (sum_le_sum (s := common I U S) (g := fun p => 2 * uses J U p)
        fun p hp => (mem_filter.mp hp).2) ?_
      exact sum_le_sum_of_subset_of_nonneg (show common I U S ⊆ S from fun _ h => (mem_filter.mp h).1) fun p _ _ =>
        mul_nonneg (by norm_num) (uses_nonneg _ _ _)
    rw [he] at h
    linarith
  · have h : ∑ p ∈ S, H * uses J U p ≤
        ∑ p ∈ S, ((if p ∈ common I U S then H*C else 0) +
          C * omitFee H C (count I U (S.erase p))) := by
      refine sum_le_sum fun p hp => ?_
      have hu : count I U (S.erase p) + uses J U p = C := erased_plus_uses I U S p
      split
      · have hle : uses J U p ≤ C := by linarith [count_nn I U (S.erase p)]
        exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hle hh.le)
          (mul_nonneg hC.le (fee_nn I U S H hh.le p))
      · rename_i hn
        have hr : 2 * uses J U p < C := lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hp,h⟩)
        have hgt : ¬ 2 * count I U (S.erase p) ≤ C := by linarith
        rw [zero_add,omitFee,ite_eq_right hgt,mul_div_cancel₀ _ hC.ne',
          show C - count I U (S.erase p) = uses J U p by linarith]
    have hs : S.filter (fun p => p ∈ common I U S) = common I U S := by
      ext p
      rw [mem_filter]
      exact and_iff_right_of_imp fun hp => (mem_filter.mp hp).1
    rw [← mul_sum,he,sum_add_distrib,← sum_filter,hs,sum_const,nsmul_eq_mul,← mul_sum] at h
    apply le_of_mul_le_mul_left _ hC
    rw [omission,ite_eq_left hc]
    unfold C at *
    linarith

omit [Fintype α] in
theorem few_common {k j H B : ℝ} (hk : 0 < k) (hj : 0 < j) (hb : 0 ≤ B)
    (cap : k ≤ H*B) (width : ∀ i ∈ I, ((U i).card : ℝ) = k-1)
    (hh : 0 < H) (hc : H ≤ count I U S)
    (few : ((common I U S).card:ℝ) < k-1-k/j) :
    1 ≤ j * B / k^2 * omission I U H S := by
  have hd : k/j ≤ k-1-(common I U S).card := by linarith
  have hm := (mul_le_mul_of_nonneg_left hd hh.le).trans (common_size I U S width hh hc).2
  calc
    1 ≤ H * B / k := (one_le_div hk).mpr cap
    _ = j * B / k^2 * (H * (k/j)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

end ErdosAsymptotic.Grid
