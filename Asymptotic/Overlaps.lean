module
public import Asymptotic.PhaseSum
public import Asymptotic.Discard

@[expose] public section
noncomputable section
namespace ErdosAsymptotic.Colour
open Finset Grid Late

private theorem overlap_density {k N step J z y : ℕ} (hk : 2 ≤ k)
    (hn : N = k*step) (hs : 0 < step) (h : y = z + 4*J*step) (hy : y ≤ N) :
    ((y : ℝ)/N * (1-z/(N:ℝ)))^(k-2) * (((y : ℝ)-z)/N)^2 ≤
      (1/4:ℝ)^(k-2) * Real.exp (8*J) * (4*(J:ℝ)/k)^2 := by
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hn' : (0:ℝ) < N := Nat.cast_pos.mpr (by rw [hn]; exact Nat.mul_pos (by omega) hs)
  have hd : ((y:ℝ)-z)/N = 4*(J:ℝ)/k := by
    rw [h,hn]
    push_cast
    rw [add_sub_cancel_left]
    field_simp
  have hz : 0 ≤ 1-z/(N:ℝ) :=
    sub_nonneg.mpr ((div_le_one hn').mpr (by exact_mod_cast (show z ≤ N by omega)))
  have hb : (y:ℝ)/N * (1-z/(N:ℝ)) ≤ 1/4 * Real.exp (8*J/k) := by
    have he : 1-z/(N:ℝ) = 1 + 4*(J:ℝ)/k - y/N := by rw [← hd,sub_div]; ring
    calc
      _ ≤ 1/4 * (1 + 4*(J:ℝ)/k)^2 := by
        rw [he]
        nlinarith only [sq_nonneg ((1+4*(J:ℝ)/k)-2*(y/(N:ℝ)))]
      _ ≤ 1/4 * (Real.exp (4*(J:ℝ)/k))^2 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _
      _ = _ := by rw [sq,← Real.exp_add]; congr 2; ring
  rw [hd]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  refine (pow_le_pow_left₀ (by positivity) hb (k-2)).trans ?_
  rw [mul_pow, ← Real.exp_natCast_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ (k:ℝ)*(8*J/k) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le k 2)) (by positivity)
    _ = _ := mul_div_cancel₀ _ hk'.ne'

private theorem overlap_sum {k J : ℕ} (M : ℝ) (hk : 2 ≤ k)
    (hl : (J:ℝ)^3 * Real.exp (8*J) ≤ k) :
    M * M * (200*J) * ((1/4:ℝ)^(k-2) * Real.exp (8*J) * (4*(J:ℝ)/k)^2) ≤
      51200 * M^2 * (1/4:ℝ)^k / k := by
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hp : (1/4:ℝ)^k = (1/4:ℝ)^(k-2) * (1/4:ℝ)^2 :=
    by rw [← pow_add,Nat.sub_add_cancel hk]
  rw [hp]
  calc
    _ = (3200 * M^2 * (1/4:ℝ)^(k-2) / k^2) * ((J:ℝ)^3 * Real.exp (8*J)) := by ring
    _ ≤ (3200 * M^2 * (1/4:ℝ)^(k-2) / k^2) * k :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by field_simp; ring

private theorem overlap_index {a b x J step : ℕ} (hs : 0 < step) (hJ : 10 ≤ J)
    (hb : b = a+200*J*step) (hlo : a+20*J*step < x) (hhi : x+20*J*step ≤ b) :
    ∃ i ∈ range (200*J), a+i*step < x ∧ x+3*J*step ≤ a+i*step+4*J*step := by
  let m := x-a-1
  let i := m/step
  have hd : i*step ≤ m := Nat.div_mul_le_self _ _
  have hr : m%step + i*step = m := by rw [mul_comm i]; exact Nat.mod_add_div _ _
  have hu := Nat.mod_lt m hs
  have hj : step ≤ J*step := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨i,mem_range.mpr ((Nat.div_lt_iff_lt_mul hs).mpr ?_),?_,?_⟩
  · unfold m; omega
  · unfold m at hd; omega
  · simp only [mul_assoc] at *
    unfold m at hr hu
    omega

/-- Cover the relevant minima by 200J consecutive cells. Each multiple
intersection forces two ranks into the same enlarged cell. -/
theorem overlaps : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {H : Finset (Finset V)}
      {k N step J a b : ℕ} [NeZero N], Uniform k H → 2 ≤ k → 10 ≤ J →
      N = k*step → 0 < step → b = a+200*J*step → b+4*J*step ≤ N →
      (J:ℝ)^3 * Real.exp (8*J) ≤ k →
      E (fun r : V → Fin N => let t := tick ∘ r;
         bit (∃ B ∈ H, ∃ x ∈ B, (∀ y ∈ B, t x ≤ t y) ∧
           a+20*J*step < t x ∧ t x+20*J*step ≤ b ∧
           (∃ A ∈ H, (∀ z ∈ A, t z ≤ t x+3*J*step) ∧ 1 < (A ∩ B).card))) ≤
        C * (H.card:ℝ)^2 * (1/4:ℝ)^k / k := by
  refine ⟨51200,by norm_num,?_⟩
  intro V _ _ H k N step J a b _ hu hk hj hn hs hb hN hl
  let I := (H ×ˢ H) ×ˢ range (200*J)
  let Q (p : (Finset V × Finset V) × ℕ) (r : V → Fin N) :=
    2 ≤ (p.1.1 ∩ p.1.2).card ∧
    (∀ x ∈ p.1.1, tick (r x) ≤ a+p.2*step+4*J*step) ∧
    ∀ y ∈ p.1.2, a+p.2*step < tick (r y)
  refine (union_bound (I := I) (Q := Q) ?_).trans ?_
  · rintro r ⟨B,hB,x,_,hm,hlo,hhi,A,hA,ha,hi⟩
    obtain ⟨i,him,hl',hh'⟩ := overlap_index hs hj hb hlo hhi
    exact ⟨((A,B),i),mem_product.mpr ⟨mem_product.mpr ⟨hA,hB⟩,him⟩,
      hi,fun z hz => (ha z hz).trans hh',fun y hy => hl'.trans_le (hm y hy)⟩
  calc
    _ ≤ ∑ _p ∈ I, (1/4:ℝ)^(k-2) * Real.exp (8*J) * (4*(J:ℝ)/k)^2 := by
      refine sum_le_sum ?_
      rintro ⟨⟨A,B⟩,i⟩ hp
      simp only [I,mem_product,mem_range] at hp
      obtain ⟨⟨hA,hB⟩,hi⟩ := hp
      have hy : a+i*step+4*J*step ≤ N := by
        have := Nat.mul_le_mul_right step hi.le
        omega
      by_cases hm : 2 ≤ (A ∩ B).card
      · simp only [Q,hm,true_and]
        exact (Discard.overlap A B (hu A hA) (hu B hB) hm (Nat.le_add_right _ _) hy).trans
          (overlap_density hk hn hs rfl hy)
      simp only [Q,hm,false_and]
      rw [show bit False = 0 from bit_neg id,E_const]
      positivity
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      simp only [I,card_product,card_range,Nat.cast_mul,Nat.cast_ofNat]
      exact overlap_sum _ hk hl

end ErdosAsymptotic.Colour
