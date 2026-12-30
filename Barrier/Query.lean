import Barrier.RareCenters

noncomputable section
namespace Barrier.Restrict
open Real Finset ErdosAsymptotic.Grid
variable {I X : Type} [Fintype I] {b η d : ℝ} {s p l r : Side I}

def through (s : Side I) (H : I → Prop) := ∑ i, s.w i * bit (H i)

structure Single (H : I → Prop) (s p l r : Side I) : Prop where
  stay : ∀ i, p.w i = s.w i
  colored : ∀ i, l.marks i = s.marks i ∧ r.marks i = s.marks i
  marks : ∀ i, p.marks i = s.marks i + bit (H i)
  left : ∀ i, l.w i = s.w i * (1 + bit (H i))
  right : ∀ i, r.w i = s.w i * (1 - bit (H i))

structure Pair (H G : I → Prop) (s p l r : Side I) : Prop where
  stay : ∀ i, p.w i = s.w i
  marks : ∀ i, p.marks i = s.marks i ∧ l.marks i = s.marks i ∧ r.marks i = s.marks i
  left : ∀ i, l.w i = s.w i * (1 + bit (H i)) * (1 - bit (G i))
  right : ∀ i, r.w i = s.w i * (1 - bit (H i)) * (1 + bit (G i))

variable {H G : I → Prop} {z : ℝ}

theorem Single.response (h : Single H s p l r) (hz : 0 < z) : Response z s p l r := by
  refine ⟨h.stay,fun i => (h.colored i).1,fun i => (h.colored i).2,?_⟩
  intro i
  by_cases hi : H i
  · right; simp [h.marks,h.left,h.right,bit_pos hi,hz]; ring_nf
  left; simp [h.marks,h.left,h.right,bit_neg hi,two_mul]

theorem Pair.response (h : Pair H G s p l r) : Response 0 s p l r := by
  refine ⟨h.stay,fun i => (h.marks i).2.1,fun i => (h.marks i).2.2,?_⟩
  intro i
  refine Or.inl ⟨(h.marks i).1,?_,Or.inl rfl⟩
  have := s.nn i
  by_cases hi : H i <;> by_cases gi : G i <;>
    simp [h.left,h.right,bit,hi,gi] <;> linarith

theorem Single.quad (h : Single H s p l r) : fee s l r = 2 * through s H ^ 2 := by
  have hl : total l = total s + through s H := by simp [total,through,h.left,mul_add,sum_add_distrib]
  have hr : total r = total s - through s H := by simp [total,through,h.right,mul_sub,sum_sub_distrib]
  rw [fee,hl,hr];ring

theorem Pair.loss (h : Pair H G s p l r) :
    4 * through s (fun i => H i ∧ G i) ≤ fee s l r := by
  have hh : total l + total r = 2*total s - 2*through s (fun i => H i ∧ G i) := by
    unfold total through
    rw [← sum_add_distrib,mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : H i <;> by_cases gi : G i <;>
      simp [h.left,h.right,bit,hi,gi] <;> ring
  unfold fee
  linarith only [hh,sq_nonneg (total l-total s),sq_nonneg (total r-total s)]

variable {S P L R : Node I} {H' G' : I → Prop}

/-- z = p/2 in normalized row weights. The per-step fee also
pays an external drift up to the indicated amount. -/
theorem single_query (hp : Single H S.pos P.pos L.pos R.pos)
    (hn : Single H' S.neg P.neg R.neg L.neg)
    (h₁ : total S.pos ≤ 1) (h₂ : total S.neg ≤ 1)
    (hz : z = max (through S.pos H) (through S.neg H') / 2)
    (h₃ : 0 < z) (h₄ : 4*η*b ≤ z)
    (hx : avg η P.extra L.extra R.extra ≤ S.extra + z^2) :
    Step η b z S P L R := by
  have h (S : Side I) (H : I → Prop) : through S H ≤ total S := by
    refine sum_le_sum fun i _ => mul_le_of_le_one_right (S.nn _) ?_
    unfold bit; split <;> norm_num
  have ht : z ≤ 1/2 := by
    rw [hz]; exact div_le_div_of_nonneg_right
      (max_le ((h _ _).trans h₁) ((h _ _).trans h₂)) (by norm_num)
  have hv : 8*z^2 ≤ fee S.pos L.pos R.pos + fee S.neg R.neg L.neg := by
    rw [hp.quad,hn.quad,hz]
    rcases le_total (through S.pos H) (through S.neg H') with hl|hr
    · rw [max_eq_right hl]; nlinarith [sq_nonneg (through S.pos H)]
    rw [max_eq_left hr]; nlinarith [sq_nonneg (through S.neg H')]
  exact ⟨hp.response h₃,hn.response h₃,h₁,h₂,⟨h₃.le,ht⟩,fun _ => h₄,hv,by linarith⟩

theorem pair_query (hp : Pair H G S.pos P.pos L.pos R.pos)
    (hn : Pair H' G' S.neg P.neg R.neg L.neg)
    (h₁ : total S.pos ≤ 1) (h₂ : total S.neg ≤ 1)
    (hd : 0 ≤ d) (hl : d ≤ through S.pos (fun i => H i ∧ G i) +
      through S.neg (fun i => H' i ∧ G' i))
    (hx : avg η P.extra L.extra R.extra ≤ S.extra + d/2) :
    Step η b 0 S P L R := by
  have hv := add_le_add hp.loss hn.loss
  exact ⟨hp.response,hn.response,h₁,h₂,⟨le_rfl,by norm_num⟩,by simp,by linarith,by linarith⟩

theorem choose_terminal (g : X → Node I) (rank : X → ℕ) (done : X → Prop)
    (he : 0 < η) (he' : η ≤ 1/2) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (next : ∀ i, ¬ done i → ∃ p l r z, rank p < rank i ∧ rank l < rank i ∧ rank r < rank i ∧
      Step η b z (g i) (g p) (g l) (g r))
    (i : X) (h : score b (g i) 0 0 ≤ 5/2) :
    ∃ j, done j ∧ total (g j).pos < 1 ∧ total (g j).neg < 1 ∧ (g j).extra ≤ 5/2 ∧
      ∀ k, rare (g j).pos k ≤ 5/2 * exp (5*(5/2)-b*k) ∧
        rare (g j).neg k ≤ 5/2 * exp (5*(5/2)-b*k) := by
  obtain ⟨j,x,v,hj,hv,hs⟩ := terminal g rank done he he' hb hb' next i 0 0 le_rfl
  exact ⟨j,hj,insured _ hb hv (by norm_num) (hs.trans h)⟩

end Barrier.Restrict
