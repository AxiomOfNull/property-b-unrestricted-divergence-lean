import Barrier.Short

noncomputable section
namespace Barrier.Product
open Finset Real ErdosAsymptotic.Grid Series
variable {V R : Type} [Fintype V] [DecidableEq V] [Fintype R]
    (ν : Law R) (E : R → Finset V)

def active := univ.filter fun i => 0 < ν.p i
def degree (v : V) := ∑ i ∈ active ν, bit (v ∈ E i)
def volume (e : Finset V) := ∑ i ∈ active ν, ((E i \ e).card:ℝ)
def rectangle (e : Finset V) :=
  ∑ i ∈ active ν, ((e \ E i).card:ℝ) * ((E i \ e).card:ℝ)
def frequent (e : Finset V) (L : ℝ) :=
  univ.filter fun v => v ∉ e ∧ L < degree ν E v
def boxCount (e : Finset V) (L : ℝ) (z : V × V) :=
  if degree ν E z.2 ≤ L then
    ∑ i ∈ active ν, bit (z.1 ∈ e \ E i) * bit (z.2 ∈ E i \ e)
  else 0

theorem frequent_size (e : Finset V) (L : ℝ) :
    ((frequent ν E e L).card:ℝ)*L ≤ volume ν E e := by
  have h : volume ν E e = ∑ v, ∑ i ∈ active ν, bit (v ∈ E i \ e) := by
    rw [sum_comm]; simp_rw [Array.sum_member]; rfl
  rw [h,← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (frequent ν E e L))
    fun v _ _ => sum_nonneg fun _ _ => bit_nn _)
  refine sum_le_sum fun v hv => ?_
  have hh := (mem_filter.mp hv).2
  simpa only [degree,mem_sdiff,hh.1,not_false_eq_true,and_true] using hh.2.le

omit [Fintype V] in
theorem box_nn (e : Finset V) (L : ℝ) (z : V × V) : 0 ≤ boxCount ν E e L z := by
  unfold boxCount
  split
  · exact sum_nonneg fun _ _ => mul_nonneg (bit_nn _) (bit_nn _)
  · exact le_rfl

omit [Fintype V] in
theorem box_height (e : Finset V) {L : ℝ} (hL : 0 ≤ L) (z : V × V) :
    boxCount ν E e L z ≤ L*bit (z.1 ∈ e) := by
  unfold boxCount
  split
  case isFalse => exact mul_nonneg hL (bit_nn _)
  rename_i h
  by_cases hx : z.1 ∈ e
  · rw [bit_pos hx,mul_one]
    refine (sum_le_sum ?_).trans h
    intro i _
    rw [← Array.bit_and]
    by_cases hv : z.2 ∈ E i
    · rw [bit_pos hv]; unfold bit; split <;> norm_num
    · rw [bit_neg hv,bit_neg (fun hh : z.1 ∈ e \ E i ∧ z.2 ∈ E i \ e => hv (mem_sdiff.mp hh.2).1)]
  · simp only [mem_sdiff,hx,false_and,bit_neg (show ¬False from id),zero_mul,sum_const_zero,mul_zero,le_refl]

theorem box_area (e : Finset V) (L : ℝ) :
    ∑ z, boxCount ν E e L z ≤ rectangle ν E e := by
  let f (z : V × V) i := bit (z.1 ∈ e \ E i) * bit (z.2 ∈ E i \ e)
  have h (z) : boxCount ν E e L z ≤ ∑ i ∈ active ν, f z i := by
    unfold boxCount
    split
    · exact le_rfl
    · exact sum_nonneg fun _ _ => mul_nonneg (bit_nn _) (bit_nn _)
  refine (sum_le_sum fun z _ => h z).trans_eq ?_
  rw [sum_comm]
  simp only [f,Fintype.sum_prod_type,← mul_sum,Array.sum_member,← sum_mul,rectangle]

def pairBit (s : Finset V) (z : V × V) := bit (z.1 ∈ s) * bit (z.2 ∈ s)

theorem box_charge (s e : Finset V) (L : ℝ) (v : V) :
    bit (supported ν E s v) ≤ bit (v ∈ s ∩ e) +
      bit (v ∈ frequent ν E e L) * bit (v ∈ s) + missed (fun _ : Unit => e) s () * bit (v ∈ s) +
      ∑ u, boxCount ν E e L (u,v) * pairBit s (u,v) := by
  let A := bit (v ∈ s ∩ e)
  let B := bit (v ∈ frequent ν E e L) * bit (v ∈ s)
  let C := bit (Disjoint s e) * bit (v ∈ s)
  let D u := boxCount ν E e L (u,v) * pairBit s (u,v)
  have hA : 0 ≤ A := bit_nn _
  have hB : 0 ≤ B := mul_nonneg (bit_nn _) (bit_nn _)
  have hC : 0 ≤ C := mul_nonneg (bit_nn _) (bit_nn _)
  have hd u (_ : u ∈ (univ : Finset V)) : 0 ≤ D u :=
    mul_nonneg (box_nn _ _ _ _ _) (mul_nonneg (bit_nn _) (bit_nn _))
  have hD := sum_nonneg hd
  change _ ≤ A+B+C+∑ u, D u
  by_cases hv : supported ν E s v
  case neg =>
    rw [bit_neg hv]
    exact add_nonneg (add_nonneg (add_nonneg hA hB) hC) hD
  rw [bit_pos hv]
  obtain ⟨i,hi,he⟩ := hv
  obtain ⟨hs,hvi⟩ := mem_inter.mp (he.symm ▸ mem_singleton_self v : v ∈ s ∩ E i)
  by_cases hve : v ∈ e
  · have : A = 1 := bit_pos (mem_inter.mpr ⟨hs,hve⟩); linarith
  by_cases hf : L < degree ν E v
  · have : B = 1 := by unfold B frequent; rw [bit_pos (mem_filter.mpr ⟨mem_univ v,hve,hf⟩ :
        v ∈ frequent ν E e L),bit_pos hs,one_mul]
    linarith
  by_cases hx : Disjoint s e
  · have : C = 1 := by unfold C; rw [bit_pos hx,bit_pos hs,one_mul]
    linarith
  obtain ⟨x,hx,hxe⟩ := not_disjoint_iff.mp hx
  have hxi : x ∉ E i := fun hm => hve ((mem_singleton.mp
    (he ▸ mem_inter.mpr ⟨hx,hm⟩ : x ∈ ({v} : Finset V))) ▸ hxe)
  have h : 1 ≤ D x := by
    unfold D pairBit boxCount
    rw [bit_pos hx,bit_pos hs,one_mul,mul_one,ite_eq_left (le_of_not_gt hf)]
    refine le_trans ?_ (single_le_sum (f := fun j => bit (x ∈ e \ E j) * bit (v ∈ E j \ e))
      (fun _ _ => mul_nonneg (bit_nn _) (bit_nn _)) (mem_filter.mpr ⟨mem_univ i,hi⟩))
    rw [bit_pos (mem_sdiff.mpr ⟨hxe,hxi⟩),bit_pos (mem_sdiff.mpr ⟨hvi,hve⟩),one_mul]
  linarith only [hA,hB,hC,h.trans (single_le_sum hd (mem_univ x))]

end Barrier.Product
