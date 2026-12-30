module
public import Asymptotic.PhaseSum
public import Asymptotic.Discard

@[expose] public section
noncomputable section
namespace ErdosAsymptotic.Colour
open Grid Late Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {k N a b step J z : ℕ} {H : Finset (Finset V)}

theorem cover_cost {Ω ι : Type*} [Fintype Ω] {P : Ω → Prop} (I : Finset ι)
    (Q : ι → Ω → Prop) (c : ℝ) (h : ∀ t, P t → ∃ i ∈ I, Q i t)
    (hq : ∀ i ∈ I, E (fun t => bit (Q i t)) ≤ c) :
    E (fun t => bit (P t)) ≤ I.card * c := by
  refine (union_bound h).trans ((sum_le_sum hq).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul]

/-- In a cell with no trace, the two private parts of the pair are
separated by at least (J-1) steps. Only the shared label can be in the
short interval. -/
def emptyCell (A B : Finset V) (z J step : ℕ) (r : V → Fin N) :=
  (A ∩ B).card = 1 ∧
  (∀ x ∈ A \ B, tick (r x) ≤ z-(J-1)*step) ∧
  (∀ x ∈ B \ A, z < tick (r x)) ∧
  (∀ x ∈ A ∩ B, z < tick (r x) ∧ tick (r x) ≤ z+(J+1)*step)

theorem sep_power (hk : 10 ≤ k) (hj : 10 ≤ J) (hn : N = k*step)
    (hs : 0 < step) (hl : (J-1)*step ≤ z) (hz : z ≤ N) :
    ((((z-(J-1)*step:ℕ):ℝ)/N) * (1-(z:ℝ)/N))^(k-1) ≤
      (1/4:ℝ)^(k-1) * Real.exp (-(J:ℝ)/10) := by
  have hk' : (10:ℝ) ≤ k := by exact_mod_cast hk
  have hj' : (10:ℝ) ≤ J := by exact_mod_cast hj
  have kp : (0:ℝ) < k := by linarith
  have np : (0:ℝ) < N := by rw [hn]; positivity
  have h₁ : 0 ≤ 1-(z:ℝ)/N := sub_nonneg.mpr ((div_le_one np).mpr (by exact_mod_cast hz))
  let x := ((z-(J-1)*step:ℕ):ℝ)/N
  let y := 1-(z:ℝ)/N
  have hx : 0 ≤ x := by unfold x; positivity
  have eq : x+y = 1-((J:ℝ)-1)/k := by
    unfold x y
    rw [Nat.cast_sub hl, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ J), Nat.cast_one,
      show (N:ℝ) = k*(step:ℝ) by exact_mod_cast hn]
    field_simp
    ring
  let u := -((J:ℝ)-1)/k
  have h₂ : x+y ≤ Real.exp u := by
    rw [eq]
    exact le_trans (le_of_eq (by unfold u; ring)) (Real.add_one_le_exp u)
  have hp : x*y ≤ 1/4 * Real.exp u := by
    have h₃ : x+y ≤ 1 := by rw [eq]; exact sub_le_self _ (div_nonneg (by linarith) kp.le)
    have h₄ : (x+y)^2 ≤ x+y := by nlinarith [show 0 ≤ y from h₁]
    nlinarith [sq_nonneg (x-y)]
  refine (pow_le_pow_left₀ (mul_nonneg hx h₁) hp (k-1)).trans ?_
  rw [mul_pow,← Real.exp_natCast_mul]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
  unfold u
  field_simp
  nlinarith

theorem empty_cell [NeZero N] (A B : Finset V) (ha : A.card = k) (hb : B.card = k)
    (hk : 10 ≤ k) (hj : 10 ≤ J) (hn : N = k*step)
    (hs : 0 < step) (hl : (J-1)*step ≤ z) (hz : z+(J+1)*step ≤ N) :
    E (fun r : V → Fin N => bit (emptyCell A B z J step r)) ≤
      (1/4:ℝ)^(k-1) * Real.exp (-(J:ℝ)/10) * (((J:ℝ)+1)/k) := by
  have kp : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  by_cases hi : (A ∩ B).card = 1
  case neg =>
    simp only [emptyCell,hi,false_and,bit_neg not_false,E_const]
    positivity
  let D : Fin 3 → Finset V := ![A \ B, B \ A, A ∩ B]
  let P : Fin 3 → Fin N → Prop :=
    ![fun u => tick u ≤ z-(J-1)*step, fun u => z < tick u,
      fun u => z < tick u ∧ tick u ≤ z+(J+1)*step]
  have hd : Pairwise (fun i j => Disjoint (D i) (D j)) := by
    intro i j ne
    fin_cases i <;> fin_cases j <;> simp_all [D,disjoint_left]
  have he (r : V → Fin N) : emptyCell A B z J step r ↔
      ∀ i ∈ univ, ∀ x ∈ D i, P i (r x) := by
    simp [emptyCell,hi,Fin.forall_fin_succ,D,P]
  have hz' : z ≤ N := by omega
  have hA := card_sdiff_add_card_inter A B
  have hB := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at hB
  have hf : (((z+(J+1)*step:ℕ):ℝ)-z)/N = ((J:ℝ)+1)/k := by
    rw [show (N:ℝ) = k*(step:ℝ) by exact_mod_cast hn]
    push_cast
    field_simp
    ring
  simp_rw [he]
  rw [Discard.blocks _ D hd P, Fin.prod_univ_three]
  simp [D,P,
    tick_cdf,Discard.above hz',Discard.interval (Nat.le_add_right _ _) hz,
    min_eq_left (show z-(J-1)*step ≤ N by omega), hi,
    show (A \ B).card = k-1 by omega, show (B \ A).card = k-1 by omega]
  simp at hf
  rw [← mul_pow,hf]
  simpa using mul_le_mul_of_nonneg_right (sep_power hk hj hn hs hl hz')
    (by positivity : 0 ≤ ((J:ℝ)+1)/k)

def emptyEvent (H : Finset (Finset V)) (a b J step : ℕ) (r : V → Fin N) : Prop :=
  let t := tick ∘ r
  ∃ B ∈ H, ∃ x ∈ B, (∀ y ∈ B, t x ≤ t y) ∧ a + 20*J*step < t x ∧ t x + 20*J*step ≤ b ∧
    ∃ v ∈ group B t (t x+J*step), ∃ S ∈ tails H B v, ∀ y ∈ S, t y ≤ t x-J*step

theorem poly_exp {u : ℝ} (hu : 1 ≤ u) :
    u * (1+12*u) * Real.exp (-u/10) ≤ 2600 := by
  have he := Real.pow_div_factorial_le_exp (u/10) (by linarith) 2
  norm_num [Nat.factorial] at he
  rw [neg_div, Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  nlinarith

theorem empty_aggregate [NeZero N] (hu : Uniform k H) (hk : 10 ≤ k) (hj : 10 ≤ J)
    (hn : N = k*step) (hs : 0 < step) (he : b = a+200*J*step)
    (hl : J*step ≤ a) (hw : b+4*J*step ≤ N) :
    E (fun r : V → Fin N => bit (emptyEvent H a b J step r)) ≤
      2080000 * (H.card:ℝ)^2 * (1/4:ℝ)^k / k := by
  let Q (i : (Finset V × Finset V) × ℕ) := emptyCell (N := N) i.1.1 i.1.2 (a+i.2*step) J step
  let F := (H ×ˢ H) ×ˢ range (200*J)
  let c := (1/4:ℝ)^(k-1) * Real.exp (-(J:ℝ)/10) * (((J:ℝ)+1)/k)
  refine le_trans (cover_cost F Q c ?_ ?_) ?_
  · rintro r ⟨B,hB,x,_,hmin,hx,hu',v,hv,S,hS,ht⟩
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hS
    obtain ⟨ha,hAB⟩ := mem_filter.mp hA
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    let i := (tick (r x)-a-1)/step
    have h₁ : i*step ≤ tick (r x)-a-1 := Nat.div_mul_le_self _ _
    have h₂ : tick (r x)-a-1 < (i+1)*step := Nat.div_lt_iff_lt_mul hs |>.mp (Nat.lt_succ_self i)
    have h₃ : i < 200*J := (Nat.div_lt_iff_lt_mul hs).mpr (by simp only [Function.comp_apply] at *; omega)
    refine ⟨((A,B),i),mem_product.mpr ⟨mem_product.mpr ⟨ha,hB⟩,mem_range.mpr h₃⟩,?_⟩
    change emptyCell A B (a+i*step) J step r
    simp only [Function.comp_apply] at hx hu' hv' hmin ht
    rw [Nat.add_mul,one_mul] at h₂
    refine ⟨by rw [hAB,card_singleton],?_,?_,?_⟩
    · intro y hy
      have ha' := ht y (mem_erase.mpr ⟨fun e => (mem_sdiff.mp hy).2 (e ▸ hv),(mem_sdiff.mp hy).1⟩)
      have hj' : (J-1)*step + step = J*step := by
        rw [← Nat.succ_mul,show (J-1).succ = J by omega]
      omega
    · intro y hy
      have := hmin y (mem_sdiff.mp hy).1
      omega
    · rw [hAB,Nat.add_mul J 1,one_mul]
      intro y hy
      rw [mem_singleton] at hy
      subst y
      have := hmin v hv
      omega
  · rintro ⟨⟨A,B⟩,i⟩ hi
    obtain ⟨h,hi⟩ := mem_product.mp hi
    obtain ⟨ha,hb⟩ := mem_product.mp h
    have h₁ := Nat.mul_le_mul_right step (mem_range.mp hi).le
    have h₂ := Nat.mul_le_mul_right step (by omega : J+1 ≤ 4*J)
    have h₃ := Nat.mul_le_mul_right step (Nat.sub_le J 1)
    exact empty_cell A B (hu A ha) (hu B hb) hk hj hn hs
      (h₃.trans (hl.trans (Nat.le_add_right a (i*step)))) (by omega)
  · unfold F c
    rw [card_product,card_product,card_range,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
    have hJ : (1:ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
    have hp : ((J:ℝ)+1)*J*Real.exp (-(J:ℝ)/10) ≤ 2600 := by
      refine le_trans ?_ (poly_exp hJ)
      exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
    have he' : (1/4:ℝ)^(k-1) = 4 * (1/4:ℝ)^k := by
      conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k),pow_succ]
      ring
    rw [he']
    push_cast
    convert mul_le_mul_of_nonneg_left hp
      (by positivity : 0 ≤ (800:ℝ)*(H.card:ℝ)^2*(1/4:ℝ)^k/k) using 1 <;> ring

end ErdosAsymptotic.Colour
