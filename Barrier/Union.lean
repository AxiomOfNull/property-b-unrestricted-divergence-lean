import Barrier.Transfer
noncomputable section
namespace Barrier
open Finset Real ErdosAsymptotic.Grid

def fair (I : Type) [Fintype I] [Nonempty I] : Law I where
  p _ := 1/(Fintype.card I:ℝ)
  nn _ := by positivity
  unit := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]

variable {V I X : Type} [Fintype V] [DecidableEq V] [Fintype I] [Nonempty I]
    [Fintype X] (J : X → I → Finset V)
def unionRows (x : X) := univ.biUnion (J x)

omit [Fintype X] [Fintype V] [Nonempty I] in
theorem sub_union (x i) : J x i ⊆ unionRows J x :=
  fun _ hv => mem_biUnion.mpr ⟨i,mem_univ _,hv⟩

omit [Fintype X] [Fintype V] [Nonempty I] in
theorem union_common (z : X × X) :
    Array.common (unionRows J) z ≤
      ∑ t : I × I, ((J z.1 t.1 ∩ J z.2 t.2).card:ℝ) := by
  let F t := J z.1 (Prod.fst t) ∩ J z.2 (Prod.snd t)
  have hs : unionRows J z.1 ∩ unionRows J z.2 ⊆ univ.biUnion F := by
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_inter.mp hv
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hv'
    exact mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_inter.mpr ⟨hi,hj⟩⟩
  unfold Array.common
  exact_mod_cast (card_le_card hs).trans (card_biUnion_le)

omit [Fintype V] in
theorem union_exp (σ : Law X) {a K : ℝ} (ha : 0 < a)
    (h : ∀ i j, (σ.pair σ).avg (fun z => exp (a*((J z.1 i ∩ J z.2 j).card:ℝ))) ≤ K) :
    Series.SelfBound σ (unionRows J) (a/(Fintype.card I:ℝ)^2) K := by
  let U := fair (I × I)
  let F (z : X × X) (t : I × I) := a*((J z.1 t.1 ∩ J z.2 t.2).card:ℝ)
  have hh (z) : a/(Fintype.card I:ℝ)^2 * Array.common (unionRows J) z ≤ U.avg (F z) := by
    refine (mul_le_mul_of_nonneg_left (union_common J z) (by positivity :
      0 ≤ a/(Fintype.card I:ℝ)^2)).trans_eq ?_
    simp only [Law.avg,U,fair,F,Fintype.card_prod,Nat.cast_mul,← mul_sum]
    ring
  refine (Law.mono (σ.pair σ) fun z => (exp_le_exp.mpr (hh z)).trans (U.exp_avg (F z))).trans ?_
  rw [Law.commute]
  exact (U.mono fun t => h t.1 t.2).trans_eq (U.const _)

end Barrier
