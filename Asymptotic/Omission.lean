module
public import Asymptotic.Integrated

@[expose] public section
noncomputable section

namespace ErdosAsymptotic.Distance
open Finset Prefix

/-- H is the cap in raw row counts, C is the current count and d the
count after deleting x. The rare-point term only needs H/C decay. -/
def omitFee (H C d : ℝ) : ℝ :=
  if 2*d ≤ C then min H d else H * (C-d) / C

theorem omit_local {H C d : ℝ} (hh : 0 < H) (hc : H ≤ C) (hd : 0 ≤ d) (hle : d ≤ C) :
    omitFee H C d ≤ 8 * (d * (potential H C - potential H d)) := by
  have hc' := hh.trans_le hc
  have ha : 0 < H+C := by positivity
  have hb : 0 < H+d := by positivity
  have hdiff : potential H C - potential H d = H*(C-d) / ((H+C)*(H+d)) := by
    unfold potential
    field_simp
    ring
  rw [hdiff, ← mul_div_assoc, ← mul_div_assoc]
  apply (le_div_iff₀ (mul_pos ha hb)).mpr
  unfold omitFee
  split
  · rename_i h
    have hmin : min H d * (H+d) ≤ 2*H*d := by
      have h₁ := mul_le_mul_of_nonneg_right (min_le_left H d) hd
      have h₂ := mul_le_mul_of_nonneg_right (min_le_right H d) hh.le
      linarith
    have hmax : H+C ≤ 4*(C-d) := by linarith
    calc
      _ = min H d * (H+d) * (H+C) := by ring
      _ ≤ 2*H*d * (4*(C-d)) := mul_le_mul hmin hmax ha.le (by positivity)
      _ = _ := by ring
  · rename_i h
    have h₁ : H+C ≤ 2*C := by linarith
    have h₂ : H+d ≤ 4*d := by linarith
    have hgap := sub_nonneg.mpr hle
    refine (mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ hb.le (by positivity))
      (by positivity : 0 ≤ H*(C-d)/C)).trans_eq ?_
    field_simp
    ring

variable {α ι : Type*} [DecidableEq α] (I : Finset ι) (U : ι → Finset α)

theorem count_nn (S : Finset α) : 0 ≤ count I U S := by unfold count; positivity

theorem count_mono : Monotone (count I U) := by
  intro S T h
  unfold count
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.trans h⟩

theorem count_erase (S : Finset α) (x : α) :
    count I U (S.erase x) =
      ∑ i ∈ I.filter (fun a => U a ⊆ S), if x ∉ U i then (1:ℝ) else 0 := by
  rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_one]
  have he (i : ι) : U i ⊆ S.erase x ↔ U i ⊆ S ∧ x ∉ U i := by
    constructor
    · intro hs
      exact ⟨hs.trans (erase_subset _ _),fun hx => notMem_erase _ _ (hs hx)⟩
    · exact fun ⟨hs,hx⟩ y hy =>
        mem_erase.mpr ⟨fun he => hx (he ▸ hy),hs hy⟩
  simp_rw [count, he]

theorem omission_identity (S : Finset α) (F : Finset α → ℝ) :
    (∑ i ∈ I, if U i ⊆ S then fixedLoss (U i) F S else 0) =
      ∑ x ∈ S, count I U (S.erase x) * (F S - F (S.erase x)) := by
  rw [← sum_filter]
  simp_rw [count_erase, sum_mul]
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun i _ => ?_
  unfold fixedLoss
  rw [show S \ U i = S.filter (fun x => x ∉ U i) by ext; simp, sum_filter]
  exact sum_congr rfl fun x _ => by split <;> simp

def omission (H : ℝ) (S : Finset α) : ℝ :=
  if H ≤ count I U S then ∑ x ∈ S, omitFee H (count I U S) (count I U (S.erase x)) else 0

theorem omission_charge (S : Finset α) {H : ℝ} (hh : 0 < H) :
    omission I U H S ≤ 8 * ∑ i ∈ I, if U i ⊆ S then
      fixedLoss (U i) (fun T => potential H (count I U T)) S else 0 := by
  rw [omission_identity, mul_sum]
  unfold omission
  split
  · rename_i hc
    exact sum_le_sum fun x _ =>
      omit_local hh hc (count_nn _ _ _) (count_mono _ _ (erase_subset _ _))
  · exact sum_nonneg fun x _ => mul_nonneg (by norm_num)
      (mul_nonneg (count_nn _ _ _) (sub_nonneg.mpr
        (potential_mono hh (count_nn _ _ _) (count_mono _ _ (erase_subset _ _)))))

theorem erased_plus_uses (S : Finset α) (x : α) :
    count I U (S.erase x) + uses (I.filter fun a => U a ⊆ S) U x = count I U S := by
  rw [count_erase, uses, ← sum_add_distrib]
  have he (i : ι) : (if x ∉ U i then (1:ℝ) else 0) + (if x ∈ U i then 1 else 0) = 1 := by
    by_cases h : x ∈ U i <;> simp [h]
  simp_rw [he, sum_const, nsmul_eq_mul, mul_one, count]

open Prefix in
theorem integrated_omission (V : Finset α)
    (hU : ∀ i ∈ I, U i ⊆ V) {H : ℝ} (hh : 0 < H)
    {N b : ℝ} (hb : 0 ≤ b) (hbV : 2*(V.card : ℝ) ≤ b)
    (n : ℕ) (hN : b+n ≤ N) (hN0 : 0 < N)
    (g : ℕ → ℝ) (hg : ∀ j < n, 0 ≤ g j) (B : ι → ℝ) (hB : ∀ i ∈ I, 0 ≤ B i)
    (hcap : ∀ j < n, ∀ i ∈ I, g j * ((b+j+1)/N)^(U i).card ≤ B i) :
    (∑ j ∈ range n, g j * avg ((b+j+1)/N) V (omission I U H)) ≤
      8 * ∑ i ∈ I, B i * (2*N) := by
  let F := fun (_ : ι) (S : Finset α) => potential H (count I U S)
  have hm : ∀ i ∈ I, Monotone (F i) := fun _ _ _ _ h =>
    potential_mono hh (count_nn _ _ _) (count_mono _ _ h)
  have h0 : ∀ i ∈ I, ∀ S, 0 ≤ F i S := fun _ _ _ =>
    div_nonneg (count_nn _ _ _) (add_nonneg hh.le (count_nn _ _ _))
  have h1 : ∀ i ∈ I, ∀ S, F i S ≤ 1 := fun _ _ S =>
    (div_le_one (add_pos_of_pos_of_nonneg hh (count_nn I U S))).mpr (le_add_of_nonneg_left hh.le)
  have htr := integrated_transfer V I U hU F hm h0 h1 hb hbV n hN hN0 g B hB hcap
  refine le_trans ?_ (mul_le_mul_of_nonneg_left htr (by norm_num : (0:ℝ) ≤ 8))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.mp hj
  have hjR : (j : ℝ)+1 ≤ n := by exact_mod_cast hj'
  have hp : (b+j+1)/N ≤ 1 := (div_le_one hN0).mpr (by linarith)
  rw [mul_left_comm 8, ← avg_scale _ 8]
  exact mul_le_mul_of_nonneg_left (avg_mono (by positivity) hp
    (fun S _ => omission_charge I U S hh)) (hg j hj')

end ErdosAsymptotic.Distance
