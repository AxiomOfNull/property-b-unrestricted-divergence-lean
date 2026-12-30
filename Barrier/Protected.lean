import Barrier.Query
noncomputable section
namespace Barrier.Restrict
open Real Finset ErdosAsymptotic.Grid
variable {I : Type} [Fintype I] {η d : ℝ} {S P L R : Node I} {H G H' G' : I → Prop}

def joint (S : Node I) (T : I → I → Prop) :=
  ∑ i, ∑ j, S.pos.w i * S.neg.w j * bit (T i j)

theorem aggregate (T U : I → I → Prop) (X Y : I → ℝ)
    (h : ∀ i j, avg η (P.pos.w i * P.neg.w j * bit (U i j))
        (L.pos.w i * L.neg.w j * bit (T i j))
        (R.pos.w i * R.neg.w j * bit (T i j)) ≤
      S.pos.w i * S.neg.w j * bit (T i j) + X i*Y j) :
    avg η (joint P U) (joint L T) (joint R T) ≤
      joint S T + (∑ i, X i)*(∑ j, Y j) := by
  have hh := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => h i j
  unfold avg at hh
  simp only [sum_add_distrib,← mul_sum,← sum_mul] at hh
  exact hh

theorem single_mark (hp : Single H S.pos P.pos L.pos R.pos)
    (hn : Single H' S.neg P.neg R.neg L.neg) (he : 0 ≤ η) (he' : η ≤ 1) (T : I → I → Prop) :
    avg η (joint P (fun i j => T i j ∨ H i ∧ H' j)) (joint L T) (joint R T) ≤
      joint S T + η * through S.pos H * through S.neg H' := by
  rw [through,through]
  conv_rhs => rhs;lhs;rw [mul_sum]
  refine aggregate _ _ _ _ fun i j => ?_
  have hx := mul_nonneg (S.pos.nn i) (S.neg.nn j)
  rw [hp.stay,hn.stay,hp.left,hp.right,hn.left,hn.right]
  unfold avg
  by_cases ht : T i j <;> by_cases hi : H i <;> by_cases hj : H' j <;>
    simp [bit,ht,hi,hj] <;> linarith only [hx,mul_le_mul_of_nonneg_right he' hx,
      mul_nonneg he hx]

def touched (H G : I → Prop) (i : I) := H i ∨ G i

theorem pair_mark (hp : Pair H G S.pos P.pos L.pos R.pos)
    (hn : Pair H' G' S.neg P.neg R.neg L.neg) (he : 0 ≤ η) (he' : η ≤ 1) (T : I → I → Prop) :
    avg η (joint P (fun i j => T i j ∨ H i ∧ H' j ∨ G i ∧ G' j)) (joint L T) (joint R T) ≤
      joint S T + 4 * through S.pos (touched H G) * through S.neg (touched H' G') := by
  rw [through,through]
  conv_rhs => rhs;lhs;rw [mul_sum]
  refine aggregate _ _ _ _ fun i j => ?_
  have hx := mul_nonneg (S.pos.nn i) (S.neg.nn j)
  rw [hp.stay,hn.stay,hp.left,hp.right,hn.left,hn.right]
  unfold avg touched
  by_cases ht : T i j <;> by_cases hi : H i <;> by_cases hj : H' j <;>
    by_cases gi : G i <;> by_cases gj : G' j <;> simp [bit,ht,hi,hj,gi,gj] <;>
    linarith only [hx,mul_le_mul_of_nonneg_right he' hx,mul_nonneg he hx]

theorem touch_size (s : Side I) (h₁ : through s H ≤ d) (h₂ : through s G ≤ d) :
    through s (touched H G) ≤ 2*d := by
  rw [two_mul]
  refine le_trans ?_ (add_le_add h₁ h₂)
  unfold through
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases h : H i <;> by_cases h' : G i <;> simp [touched,bit,h,h',s.nn]

end Barrier.Restrict
