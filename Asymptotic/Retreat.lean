module
public import Asymptotic.Omission

@[expose] public section
noncomputable section
namespace ErdosAsymptotic.Prefix
open Finset Distance
variable {α ι : Type*} [DecidableEq α]

theorem retain (r : ℝ) (S T A : Finset α) (ha : A ⊆ S) :
    avg r (S \ T) (fun R => if A ⊆ R ∪ T then 1 else 0) = r ^ (A \ T).card := by
  have he (R : Finset α) : A ⊆ R ∪ T ↔ A \ T ⊆ R := by
    constructor
    · exact fun h x hx => (mem_union.mp (h (mem_sdiff.mp hx).1)).resolve_right (mem_sdiff.mp hx).2
    · intro h x hx
      by_cases ht : x ∈ T
      · exact mem_union_right R ht
      · exact mem_union_left T (h (mem_sdiff.mpr ⟨hx,ht⟩))
  simp_rw [he]
  have hs : A \ T ⊆ S \ T := fun x hx =>
    mem_sdiff.mpr ⟨ha (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  rw [force r _ _ hs (fun _ => 1), avg_const, mul_one]

theorem retreat_loss (r : ℝ) (I : Finset ι) (U : ι → Finset α)
    (S T : Finset α) (ht : T ⊆ S) :
    avg r (S \ T) (fun R => count I U S - count I U (R ∪ T)) =
      ∑ a ∈ I.filter (fun a => U a ⊆ S), (1 - r ^ (U a \ T).card) := by
  let J := I.filter (fun a => U a ⊆ S)
  have hh (R : Finset α) (hr : R ⊆ S \ T) :
      count I U (R ∪ T) = ∑ a ∈ J, if U a ⊆ R ∪ T then (1:ℝ) else 0 := by
    have he : J.filter (fun a => U a ⊆ R ∪ T) = I.filter (fun a => U a ⊆ R ∪ T) := by
      ext a
      simp only [J, mem_filter]
      have hs : R ∪ T ⊆ S := union_subset (hr.trans sdiff_subset) ht
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.trans hs⟩,h.2⟩⟩
    rw [← sum_filter,he,sum_const,nsmul_eq_mul,mul_one,count]
  have eh : avg r (S \ T) (fun R => count I U (R ∪ T)) =
      avg r (S \ T) (fun R => ∑ a ∈ J, if U a ⊆ R ∪ T then (1:ℝ) else 0) := by
    refine sum_congr rfl fun R hR => ?_
    dsimp only
    rw [hh R (mem_powerset.mp hR)]
  rw [avg_sub,avg_const,eh,avg_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  exact congrArg (fun x => count I U S - x)
    (sum_congr rfl (fun a ha => retain r S T (U a) (mem_filter.mp ha).2))

/-- Ordered-pair discrepancy mass compared with the exact expected count
lost in a backward step. Both sides include every possible indexed plant. -/
theorem trace_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (I : Finset ι) (U : ι → Finset α) (S : Finset α) :
    let J := I.filter (fun a => U a ⊆ S)
    (∑ i ∈ J, ∑ a ∈ J, (1-r^((U a \ U i).card + (U i \ U a).card))) ≤
      2 * ∑ i ∈ J, avg r (S \ U i) (fun R => count I U S - count I U (R ∪ U i)) := by
  intro J
  let L := fun i a => 1-r^(U a \ U i).card
  have hm : (∑ i ∈ J, avg r (S \ U i) (fun R => count I U S - count I U (R ∪ U i))) =
      ∑ i ∈ J, ∑ a ∈ J, L i a :=
    sum_congr rfl fun i hi => retreat_loss r I U S (U i) (mem_filter.mp hi).2
  rw [hm,two_mul]
  calc
    _ ≤ ∑ i ∈ J, ∑ a ∈ J, (L i a + L a i) := by
      refine sum_le_sum fun i _ => sum_le_sum fun a _ => ?_
      have hp (i a : ι) : 0 ≤ L i a := sub_nonneg.mpr (pow_le_one₀ hr hr')
      have h := mul_nonneg (hp i a) (hp a i)
      unfold L at *
      rw [pow_add]
      linarith
    _ = _ := by simp_rw [sum_add_distrib]; exact congrArg _ sum_comm

end ErdosAsymptotic.Prefix
