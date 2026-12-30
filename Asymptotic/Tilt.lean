module
public import Asymptotic.Phase

@[expose] public section
noncomputable section
namespace ErdosAsymptotic.Colour
open Finset Grid Late

def momentCost : ℝ := 6 * 25^3 * Real.exp (1/25)

theorem cube_bound {x y j r a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hj : r*x ≤ r*j) (ha : a = 1/25-r) (hb : b = 1/25) :
    (1+x+y)^3 ≤ momentCost * Real.exp (r*j) * Real.exp (x*a) * Real.exp (y*b) := by
  have h := Real.pow_div_factorial_le_exp ((1+x+y)/25) (by positivity) 3
  norm_num [Nat.factorial] at h
  unfold momentCost
  simp only [mul_assoc, ← Real.exp_add]
  have e : (1+x+y)/25 ≤ 1/25 + r*j + x*a + y*b := by rw [ha,hb]; linarith
  linarith [Real.exp_le_exp.mpr e]

variable {β V : Type} [Fintype β] [DecidableEq β] [Fintype V] [DecidableEq V]
    {s j N step k : ℕ} {I : Bool} {r : ℝ}

theorem count_tilt (t : β → Fin N) (hr : 0 ≤ r)
    (guard : I = false ∨ j = 10 → r = 0) :
    let p := s+(j-1)*step
    let q := s+j*step
    (∑ X : Fin 3 → β, bit (allowed s j step I t X)) ≤
      momentCost * Real.exp (r*j) *
      ∑ x, bit (firstAt x s t) * Real.exp (1/25-r) ^ (band s p t).card *
        Real.exp (1/25) ^ (band p q t).card := by
  classical
  intro p q
  let A := univ.filter (allowed s j step I t)
  have he : (∑ X : Fin 3 → β, bit (allowed s j step I t X)) = (A.card : ℝ) := by
    unfold bit
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [he]
  have nn (x : β) (_ : x ∈ (univ : Finset β)) := mul_nonneg
    (mul_nonneg (bit_nn (firstAt x s t)) (pow_nonneg (Real.exp_pos (1/25-r)).le (band s p t).card))
    (pow_nonneg (Real.exp_pos (1/25)).le (band p q t).card)
  have cm : 0 ≤ momentCost := by unfold momentCost; positivity
  by_cases hA : A.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hA,card_empty,Nat.cast_zero]
    exact mul_nonneg (by positivity) (sum_nonneg nn)
  obtain ⟨X,hX⟩ := hA
  obtain ⟨_,_,⟨x,hx⟩,hc⟩ := (mem_filter.mp hX).2
  have h1 : r*(band s p t).card ≤ r*j := by
    by_cases g : I = false ∨ j = 10
    · simp [guard g]
    push Not at g
    have ht := (hc (by cases I <;> simp_all)).resolve_left g.2
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) hr
  let D := insert x (band s p t ∪ band p q t)
  have hs : A ⊆ Fintype.piFinset (fun _ : Fin 3 => D) := by
    intro Y hY
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases h : Y i = x
    · exact mem_insert.mpr (.inl h)
    have hlo := hx.2 (Y i) (mem_erase.mpr ⟨h,mem_univ _⟩)
    have hhi := (mem_filter.mp hY).2.2.1 i
    apply mem_insert_of_mem
    by_cases hp : tick (t (Y i)) ≤ p
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hlo,hp⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,lt_of_not_ge hp,hhi⟩)
  have hh := card_le_card hs
  rw [Fintype.card_piFinset_const] at hh
  have hd : D.card ≤ 1+(band s p t).card+(band p q t).card := by
    have h := card_insert_le x (band s p t ∪ band p q t)
    have h' := card_union_le (band s p t) (band p q t)
    unfold D
    omega
  refine le_trans (Nat.cast_le.mpr (hh.trans (Nat.pow_le_pow_left hd 3))) ?_
  push_cast
  have low := single_le_sum nn (mem_univ x)
  rw [bit_pos hx,one_mul] at low
  refine le_trans ?_ (mul_le_mul_of_nonneg_left low (by positivity))
  rw [← Real.exp_natCast_mul,← Real.exp_natCast_mul,← mul_assoc]
  exact cube_bound (by positivity) (by positivity) h1 rfl rfl

omit [Fintype V] in
theorem choices_tilt (B : Finset V) (hs : 0 < s)
    (hq : s+j*step ≤ N) (hr : 0 ≤ r) (guard : I = false ∨ j = 10 → r = 0) :
    let p := s+(j-1)*step
    let q := s+j*step
    choices B N s j step I ≤ momentCost * Real.exp (r*j) *
      (B.card * (1/(N:ℝ) *
        ((((p:ℝ)-s)*Real.exp (1/25-r)+((q:ℝ)-p)*Real.exp (1/25)+((N:ℝ)-q))/N)^(B.card-1))) := by
  intro p q
  refine (E_mono (fun t : B → Fin N => count_tilt (s := s) (step := step) t hr guard)).trans_eq ?_
  have hsp : s ≤ p := Nat.le_add_right _ _
  have hpq : p ≤ q := Nat.add_le_add_left (Nat.mul_le_mul_right step (Nat.sub_le _ _)) _
  rw [E_left, E_sum univ (fun t x => bit (firstAt x s t) *
    Real.exp (1/25-r) ^ (band s p t).card * Real.exp (1/25) ^ (band p q t).card)]
  simp_rw [group_moment _ _ _ hs hsp hpq hq]
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe]

def rate (j : ℕ) (I : Bool) : ℝ := if I = false ∨ j = 10 then 0 else 2/5

def offset (j : ℕ) (I : Bool) : ℝ :=
  1 + ((j:ℝ)-1)*Real.exp (1/25-rate j I) + Real.exp (1/25)

def envelope (N k j : ℕ) (I : Bool) : ℝ :=
  momentCost * Real.exp (rate j I*j) * (k * (1/(N:ℝ) *
    ((1/4:ℝ)^(k-1) * Real.exp (2*offset j I + 1))))

omit [Fintype V] in
/-- Multiply the generating function by a single plant probability
before bounding either factor. The displacement of the minimum is exact. -/
theorem choices_density (B : Finset V) (hb : B.card = k) (hk : 0 < k)
    (hn : N = k*step) (hs : 0 < s) (hj : 1 ≤ j) (hw : s+j*step+step ≤ N) (I : Bool) :
    choices B N s j step I * (((s+j*step+step:ℕ):ℝ)/N)^(k-1) ≤ envelope N k j I := by
  let p : ℝ := s+((j:ℝ)-1)*step
  let q : ℝ := s+(j:ℝ)*step
  let w : ℝ := q+step
  let a := Real.exp (1/25-rate j I)
  let b := Real.exp (1/25)
  let y := q - (p-s)*a - (q-p)*b
  have hn' : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hq : q ≤ (N:ℝ) := by unfold q; exact_mod_cast (show s+j*step ≤ N by omega)
  have hp : 0 ≤ p-s := by unfold p; rw [add_sub_cancel_left]; exact mul_nonneg (by linarith) (by positivity)
  have hqp : 0 ≤ q-p := by rw [show q-p = (step:ℝ) by unfold p q; ring]; positivity
  have hy : y ≤ N := by
    unfold y
    have ha : 0 < a := Real.exp_pos _
    have hb' : 0 < b := Real.exp_pos _
    linarith [mul_nonneg hp ha.le,mul_nonneg hqp hb'.le]
  have hnR : (N:ℝ) = k*(step:ℝ) := by exact_mod_cast hn
  have hw' : 0 ≤ w := by unfold w q; positivity
  have ht : 0 ≤ offset j I := by
    unfold offset
    have := sub_nonneg.mpr hj'
    positivity
  have he : y = w-offset j I*N/k := by
    rw [hnR]
    unfold offset y w a b q p
    field_simp
    ring
  have den := Window.density hn' hw' hy ht hk' he
  have hbase : ((p-s)*a+(q-p)*b+((N:ℝ)-q))/N = 1-y/N := by
    unfold y
    field_simp
    ring
  have hr : 0 ≤ rate j I := by unfold rate; split <;> norm_num
  have hguard (h : I = false ∨ j = 10) : rate j I = 0 := by simp [rate,h]
  have bound := choices_tilt B hs (show s+j*step ≤ N by omega) hr hguard
  dsimp only at bound
  rw [hb] at bound
  push_cast [Nat.cast_sub hj] at bound ⊢
  refine (mul_le_mul_of_nonneg_right bound (by positivity)).trans ?_
  change momentCost * Real.exp (rate j I*j) * (k * (1/(N:ℝ) *
    (((p-s)*a+(q-p)*b+((N:ℝ)-q))/N)^(k-1))) * (w/N)^(k-1) ≤ _
  rw [hbase]
  unfold envelope
  have cm : 0 ≤ momentCost := by unfold momentCost; positivity
  rw [mul_assoc, mul_assoc (k:ℝ), mul_assoc (1/(N:ℝ)), ← mul_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left den (by positivity)) (by positivity)) (by positivity)

end ErdosAsymptotic.Colour
