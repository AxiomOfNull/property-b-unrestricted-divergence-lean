import Barrier.ShadeLabel

noncomputable section
namespace Barrier.Rows
open Finset ErdosAsymptotic.Grid
open scoped Classical
variable {V R ι : Type} [Fintype V] [DecidableEq V] {D : ℕ} [NeZero D]
    (M : System V (Fin D) R) (F : Finset V)

open Triples Plant
variable {r b : V → ℕ} {n Q H e : ℝ} {L : ℕ} {hn : 0 < velocity r F}

open ErdosAsymptotic.Colour
variable {s t u j : ℕ}

def multiplier (r : V → ℕ) (D s u : ℕ) := boost*width s u*velocity r F/D

def insidePrice (r : V → ℕ) (s t u j k : ℕ) :=
  (4/3:ℝ)^j * ((∏ v ∈ F, density M s t v) *
    (multiplier F r D s u)^k * ((k:ℝ)/width s u + boost*velocity r F/D))

theorem inside_nonneg (r : V → ℕ) (s t u j k : ℕ) : 0 ≤ insidePrice M F r s t u j k := by
  have hv := prod_nonneg (s:=F) (fun v _ => density_nn M s t v)
  unfold insidePrice multiplier velocity width boost
  positivity

theorem fee_sum (D s u : ℕ) (r : V → ℕ) {K : Finset V} (hk : K ⊆ F) :
    ∑ v ∈ F, baseFee D s u r K v ≤ (K.card:ℝ)/width s u + boost*velocity r F/D := by
  refine le_trans (b:=∑ v ∈ F, ((if v ∈ K then 1/width s u else 0) + unitFee D r v))
    (sum_le_sum fun v _ => ?_) ?_
  · unfold baseFee unitFee boost
    split
    · exact le_add_of_nonneg_right (by positivity)
    exact le_add_of_nonneg_left le_rfl
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hk,
    sum_const,nsmul_eq_mul,mul_one_div]
  simp only [unitFee,velocity,div_eq_mul_inv,← sum_mul,← mul_sum,le_refl]

variable [Fintype ι] [DecidableEq ι]
theorem inside (ht : Band M b r L) (hs : s < u) (hu : u ≤ L)
    (hn : 0 < velocity r F) (a : ι → V) (hi : Function.Injective a) (ha : ∀ k, a k ∈ F) :
    pr (Caught M F s t u j (univ.image a)) ≤
      insidePrice M F r s t u j (Fintype.card ι) * ((drawLaw F r hn).iid ι).p a := by
  have hk : univ.image a ⊆ F := image_subset_iff.mpr (fun k _ => ha k)
  have h₁ := fee_sum F D s u r hk
  rw [card_image_of_injective _ hi,card_univ] at h₁
  have h₂ : ∏ v ∈ univ.image a, labelFee D s u r v =
      (multiplier F r D s u)^Fintype.card ι * ((drawLaw F r hn).iid ι).p a := by
    rw [prod_image hi.injOn]
    change _ = _ * ∏ i, (drawLaw F r hn).p (a i)
    rw [← card_univ,← prod_const,← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    simp only [drawLaw,if_pos (ha i),multiplier,labelFee]
    field_simp
  have hz := prod_nonneg (s:=F) (fun v _ => density_nn M s t v)
  have hp := ((drawLaw F r hn).iid ι).nn a
  have hm : 0 ≤ multiplier F r D s u := by unfold multiplier boost width; positivity
  have h₄ := catch_fixed M F (t:=t) (j:=j) ht hs hu hk
  rw [h₂] at h₄
  refine (h₄.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁
    (by positivity)) (by positivity))).trans_eq ?_
  unfold insidePrice;ring

end Barrier.Rows
