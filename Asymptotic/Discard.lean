module
public import Asymptotic.Exposure
public import Asymptotic.Targets

@[expose] public section
namespace ErdosAsymptotic.Discard
open Grid Late Finset

variable {V ι : Type} [Fintype V] [DecidableEq V] {N y z k : ℕ}

theorem blocks [NeZero N] (I : Finset ι) (D : ι → Finset V)
    (hd : Pairwise (fun i j => Disjoint (D i) (D j))) (P : ι → Fin N → Prop) :
    E (fun t : V → Fin N => bit (∀ i ∈ I, ∀ x ∈ D i, P i (t x))) =
      ∏ i ∈ I, (E (fun u => bit (P i u)))^(D i).card := by
  simp_rw [bit_all]
  exact independent_blocks I D hd (fun i u => bit (P i u))

theorem all_points [NeZero N] (A : Finset V) (P : Fin N → Prop) :
    E (fun t : V → Fin N => bit (∀ x ∈ A, P (t x))) =
      (E (fun u => bit (P u)))^A.card := by
  simpa using blocks (N := N) univ (fun _ : Unit => A)
    (fun _ _ h => (h (Subsingleton.elim _ _)).elim) (fun _ => P)

theorem above [NeZero N] (hz : z ≤ N) :
    E (fun u : Fin N => bit (z < tick u)) = 1 - (z : ℝ)/N := by
  have h (u : Fin N) : bit (z < tick u) = 1 - bit (tick u ≤ z) := by
    by_cases he : z < tick u
    · rw [bit_pos he,bit_neg (not_le.mpr he),sub_zero]
    rw [bit_neg he,bit_pos (le_of_not_gt he),sub_self]
  simp_rw [h]
  rw [E_sub,E_const,tick_cdf,min_eq_left hz]

theorem interval (h : z ≤ y) (hy : y ≤ N) :
    E (fun u : Fin N => bit (z < tick u ∧ tick u ≤ y)) = ((y : ℝ)-z)/N := by
  have he (u : Fin N) : bit (z < tick u ∧ tick u ≤ y) =
      bit (tick u ≤ y) - bit (tick u ≤ z) := by
    rcases le_or_gt (tick u) z with hz|hz
    · rw [bit_neg (by omega),bit_pos hz,bit_pos (hz.trans h),sub_self]
    by_cases he : tick u ≤ y <;> simp [bit,he,hz,not_le.mpr hz]
  simp_rw [he]
  rw [E_sub,tick_cdf,tick_cdf,min_eq_left hy,min_eq_left (h.trans hy),sub_div]

theorem early [NeZero N] (A : Finset V) (hy : y ≤ N) :
    E (fun t : V → Fin N => bit (∀ x ∈ A, tick (t x) ≤ y)) = ((y : ℝ)/N)^A.card := by
  rw [all_points A (fun u => tick u ≤ y),tick_cdf,min_eq_left hy]

theorem late [NeZero N] (B : Finset V) (hz : z ≤ N) :
    E (fun t : V → Fin N => bit (∀ x ∈ B, z < tick (t x))) = (1-(z : ℝ)/N)^B.card := by
  rw [all_points B (fun u => z < tick u),above hz]

theorem cell [NeZero N] (A B : Finset V) (h : z ≤ y) (hy : y ≤ N) :
    E (fun t : V → Fin N =>
      bit ((∀ x ∈ A, tick (t x) ≤ y) ∧ ∀ x ∈ B, z < tick (t x))) =
      ((y : ℝ)/N)^(A \ B).card * (1-z/(N:ℝ))^(B \ A).card *
        (((y : ℝ)-z)/N)^(A ∩ B).card := by
  let D : Fin 3 → Finset V := ![A \ B, B \ A, A ∩ B]
  let P : Fin 3 → Fin N → Prop :=
    ![fun u => tick u ≤ y, fun u => z < tick u, fun u => z < tick u ∧ tick u ≤ y]
  have hd : Pairwise (fun i j => Disjoint (D i) (D j)) := by
    intro i j ne
    fin_cases i <;> fin_cases j <;> simp_all [D,disjoint_left]
  have he (t : V → Fin N) :
      ((∀ x ∈ A, tick (t x) ≤ y) ∧ ∀ x ∈ B, z < tick (t x)) ↔
        ∀ i ∈ univ, ∀ x ∈ D i, P i (t x) := by
    simp [Fin.forall_fin_succ,D,P]
    grind
  simp_rw [he]
  rw [blocks _ D hd P, Fin.prod_univ_three]
  simp [D,P,tick_cdf,above (h.trans hy),interval h hy,min_eq_left hy]

theorem overlap [NeZero N] (A B : Finset V) (hA : A.card = k) (hB : B.card = k)
    (hi : 2 ≤ (A ∩ B).card) (h : z ≤ y) (hy : y ≤ N) :
    E (fun t : V → Fin N =>
      bit ((∀ x ∈ A, tick (t x) ≤ y) ∧ ∀ x ∈ B, z < tick (t x))) ≤
      ((y : ℝ)/N * (1-z/(N:ℝ)))^(k-2) * (((y : ℝ)-z)/N)^2 := by
  have ha := card_sdiff_add_card_inter A B
  have hb := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at hb
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hy1 : (y : ℝ)/N ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast hy)
  have h0 : (0 : ℝ) ≤ ((y : ℝ)-z)/N :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) hn.le
  have h1 : ((y : ℝ)-z)/N ≤ y/(N:ℝ) * (1-z/(N:ℝ)) := by
    have hm := mul_le_mul_of_nonneg_right hy1 (show (0:ℝ) ≤ z/(N:ℝ) by positivity)
    rw [sub_div]
    linarith
  rw [cell A B h hy, show (B \ A).card = (A \ B).card by omega, ← mul_pow,
    show k-2 = (A \ B).card + ((A ∩ B).card-2) by omega, pow_add,
    show (A ∩ B).card = (A ∩ B).card-2+2 by omega]
  rw [Nat.add_sub_cancel,pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 _) (sq_nonneg _))
    (pow_nonneg (h0.trans h1) _)

theorem pair [NeZero N] {x y : V} (hne : x ≠ y) :
    E (fun t : V → Fin N => bit (t x = t y)) ≤ 1/(N:ℝ) := by
  have one (u : Fin N) : E (fun z : Fin N => bit (z = u)) = 1/(N:ℝ) := by
    rw [E,sum_eq_single_of_mem u (mem_univ u) (fun w _ hw => bit_neg hw),bit_pos rfl,Fintype.card_fin]
  refine (union_bound (I := univ)
    (Q := fun u (t : V → Fin N) => ∀ v ∈ ({x,y} : Finset V), t v = u)
    (fun t h => ⟨t y,mem_univ _,by simp [h]⟩)).trans ?_
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have h (u : Fin N) := all_points {x,y} (fun w => w = u)
  simp_rw [h,one]
  simp [hne,nsmul_eq_mul]
  exact le_of_eq (by field_simp)

theorem collision [NeZero N] :
    E (fun t : V → Fin N => bit (¬ Function.Injective (tick ∘ t))) ≤
      (Fintype.card V:ℝ)^2 / N := by
  refine (union_bound (I := (univ : Finset (V × V)))
    (Q := fun p (t : V → Fin N) => p.1 ≠ p.2 ∧ t p.1 = t p.2) ?_).trans ?_
  · intro t h
    unfold Function.Injective at h
    push Not at h
    obtain ⟨x,y,e,ne⟩ := h
    exact ⟨(x,y),mem_univ _,ne,Fin.ext (Nat.add_right_cancel e)⟩
  · calc
      _ ≤ ∑ _p : V × V, 1/(N:ℝ) := by
        refine sum_le_sum fun p _ => ?_
        by_cases h : p.1 = p.2
        · simp [h,bit,E]
        simpa [h] using pair (N := N) h
      _ = _ := by simp [nsmul_eq_mul,sq,div_eq_mul_inv]

end ErdosAsymptotic.Discard