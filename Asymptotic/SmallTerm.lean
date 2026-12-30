module
public import Asymptotic.PhaseSum
public import Asymptotic.Discard

@[expose] public section
noncomputable section
namespace ErdosAsymptotic.Colour
open Finset Trial Grid Late

variable {V : Type} [Fintype V] [DecidableEq V] {H : Finset (Finset V)} {B : Finset V}
    {k N s J step : ℕ} [NeZero N]

/-- On the outside coordinates, allow either no late point or a single
point in the terminal window. -/
def oneLate (S : Finset V) (s w : ℕ) (a : V → Fin N) : Prop :=
  (∀ z ∈ S, tick (a z) ≤ s) ∨
    ∃ y ∈ S, (s < tick (a y) ∧ tick (a y) ≤ w) ∧ ∀ z ∈ S.erase y, tick (a z) ≤ s

theorem oneLate_bound (S : Finset V) (hS : S.card = k-1)
    (hk : 10 ≤ k) (hn : N = k*step)
    (hlo : (N:ℝ)/4 ≤ s) (hhi : s+3*J*step ≤ N) :
    E (fun a : V → Fin N => bit (oneLate S s (s+3*J*step) a)) ≤
      (1+12*(J:ℝ))*((s:ℝ)/N)^(k-1) := by
  let w := s+3*J*step
  let P (a : V → Fin N) := ∀ z ∈ S, tick (a z) ≤ s
  let Q (y : V) (a : V → Fin N) :=
    (s < tick (a y) ∧ tick (a y) ≤ w) ∧ ∀ z ∈ S.erase y, tick (a z) ≤ s
  have he (y : V) (hy : y ∈ S) : E (fun a => bit (Q y a)) =
      (3*(J:ℝ)*step/N) * ((s:ℝ)/N)^(k-1-1) := by
    let D (i : Bool) := if i then ({y} : Finset V) else S.erase y
    let R (i : Bool) (u : Fin N) := if i then (s < tick u ∧ tick u ≤ w) else tick u ≤ s
    have hd : Pairwise (fun i j => Disjoint (D i) (D j)) := by
      intro i j hij
      cases i <;> cases j <;> simp [D] at hij ⊢
    have ee (a : V → Fin N) : Q y a ↔ ∀ i ∈ univ, ∀ x ∈ D i, R i (a x) := by
      simp [Q,D,R,Bool.forall_bool,and_comm]
    simp_rw [ee]
    rw [Discard.blocks univ D hd R,Fintype.prod_bool]
    simp only [D,R,ite_true,Bool.false_eq_true,ite_false,card_singleton,pow_one,
      card_erase_of_mem hy,hS,Discard.interval (show s ≤ w by unfold w; omega) hhi,
      tick_cdf,min_eq_left (show s ≤ N by omega)]
    unfold w
    push_cast
    ring
  have bound (a : V → Fin N) : bit (oneLate S s w a) ≤
      bit (P a) + ∑ y ∈ S, bit (Q y a) := by
    by_cases hp : P a
    · rw [bit_pos hp]
      exact (bit_le (q := P a) (fun _ => hp)).trans
        ((bit_pos hp).trans_le (le_add_of_nonneg_right (sum_nonneg fun _ _ => bit_nn _)))
    by_cases ho : oneLate S s w a
    · obtain ⟨y,hy,hq⟩ := ho.resolve_left hp
      rw [bit_pos ho,bit_neg hp,zero_add,← bit_pos (show Q y a from hq)]
      exact single_le_sum (f := fun y => bit (Q y a)) (fun _ _ => bit_nn _) hy
    rw [bit_neg ho]
    exact add_nonneg (bit_nn _) (sum_nonneg fun _ _ => bit_nn _)
  refine (E_mono bound).trans ?_
  rw [E_add,E_sum S (fun a y => bit (Q y a)),sum_congr rfl he,sum_const,nsmul_eq_mul,hS]
  unfold P
  rw [Discard.early S (show s ≤ N by omega),hS,add_mul (1:ℝ),one_mul]
  refine add_le_add le_rfl ?_
  have he' : ((s:ℝ)/N)^(k-1) = (s/(N:ℝ))*((s:ℝ)/N)^(k-1-1) := by
    conv => lhs; rw [show k-1 = k-1-1+1 by omega,pow_succ']
  rw [he',← mul_assoc,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hr : (N:ℝ) = k*(step:ℝ) := by exact_mod_cast hn
  have hc : ((k-1:ℕ):ℝ) * step ≤ 4*s := by
    have hm := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le k 1) : ((k-1:ℕ):ℝ) ≤ k) (Nat.cast_nonneg (α := ℝ) step)
    linarith
  rw [← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by
    linarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) J)]) (by positivity)


omit [NeZero N] in
theorem small_mask (x : V) (hb : Fintype.card V = k) (h0 : 0 < s)
    (hq : s+J*step ≤ N) :
    E (fun b : V → Fin N =>
      bit (firstAt x s b ∧ (band s (s+J*step) b).card ≤ J)) ≤
      Real.exp ((J:ℝ)/3) * (1 / (N:ℝ) * ((N-s-(J:ℝ)*step/4)/N)^(k-1)) := by
  let p := s+J*step
  have mark (m : ℕ) (hm : m ≤ J) : 1 ≤ Real.exp ((J:ℝ)/3) * (3/4:ℝ)^m := by
    have hl : (4/3:ℝ) ≤ Real.exp (1/3) := by linarith [Real.add_one_le_exp (1/3)]
    have hh : (4/3:ℝ)^m ≤ Real.exp ((J:ℝ)/3) := by
      refine (pow_le_pow_left₀ (by norm_num) hl m).trans ?_
      rw [← Real.exp_natCast_mul]
      exact Real.exp_le_exp.mpr (by linarith [(Nat.cast_le.mpr hm : (m:ℝ) ≤ J)])
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (by positivity))
    rw [← mul_pow]
    norm_num
  have hm (b : V → Fin N) :
      bit (firstAt x s b ∧ (band s p b).card ≤ J) ≤
      Real.exp ((J:ℝ)/3) * (bit (firstAt x s b) * (3/4:ℝ)^(band s p b).card *
        (1:ℝ)^(band p p b).card) := by
    by_cases h : firstAt x s b ∧ (band s p b).card ≤ J
    · rw [bit_pos h,bit_pos h.1,one_mul,one_pow,mul_one]
      exact mark _ h.2
    rw [bit_neg h]
    have := bit_nn (firstAt x s b)
    positivity
  refine (E_mono hm).trans_eq ?_
  rw [E_left,group_moment x _ _ h0 (show s ≤ p by unfold p; omega) le_rfl hq,hb]
  unfold p
  push_cast
  congr 4
  ring

theorem small_density (hk : 10 ≤ k) (hn : N = k*step) (hq : s+J*step ≤ N) :
    Real.exp ((J:ℝ)/3) * (((N-s-(J:ℝ)*step/4)/N)*((s:ℝ)/N))^(k-1) ≤
      (1/4:ℝ)^(k-1) * Real.exp (-(J:ℝ)/10) := by
  have hN : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have hk' : (10:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hr : (N:ℝ) = k*(step:ℝ) := by exact_mod_cast hn
  have hq' : (s:ℝ)+J*step ≤ N := by exact_mod_cast hq
  let c := ((N:ℝ)-s-J*step/4)/N
  let d := (s:ℝ)/N
  have hc : 0 ≤ c := div_nonneg (by linarith [show 0 ≤ (J:ℝ)*step by positivity]) hN.le
  have hd : 0 ≤ d := by unfold d; positivity
  have hsum : c+d = -(J:ℝ)/(4*k)+1 := by
    unfold c d
    field_simp
    rw [hr]
    ring
  have hp : c*d ≤ 1/4 * Real.exp (-(J:ℝ)/(2*k)) := by
    calc
      _ ≤ 1/4 * (c+d)^2 := by nlinarith [sq_nonneg (c-d)]
      _ ≤ 1/4 * (Real.exp (-(J:ℝ)/(4*k)))^2 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (hsum.trans_le (Real.add_one_le_exp _)) _) (by norm_num)
      _ = _ := by rw [sq,← Real.exp_add]; congr 2; ring
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hc hd) hp (k-1))
    (Real.exp_pos ((J:ℝ)/3)).le).trans ?_
  rw [mul_pow,← Real.exp_natCast_mul,mul_left_comm,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
  field_simp
  linarith [mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg (α := ℝ) J),
    Nat.cast_nonneg (α := ℝ) J]


omit [NeZero N] in
theorem split_bit (B : Finset V) (f : (B → Fin N) → Prop)
    (g : (Outside B → Fin N) → Prop) :
    E (fun r : V → Fin N => bit (f (fun x => r x.val) ∧ g (fun y => r y.val))) =
      E (fun b => bit (f b)) * E (fun a => bit (g a)) := by
  rw [E_split (fun x => x ∈ B)]
  have hin (b : B → Fin N) (a : Outside B → Fin N) :
      (fun x : B => join B b a x.val) = b := by
    funext x
    simp [join,Equiv.piEquivPiSubtypeProd,x.property]
  have hout (b : B → Fin N) (a : Outside B → Fin N) :
      (fun y : Outside B => join B b a y.val) = a := by
    funext y
    simp [join,Equiv.piEquivPiSubtypeProd,y.property]
  unfold join at hin hout
  simp_rw [hin,hout,bit_and,E_left]
  rw [← E_right]
  have fi {i j : Fintype (B → Fin N)} (h : (B → Fin N) → ℝ) : @E _ i h = @E _ j h := by
    cases Subsingleton.elim i j
    rfl
  exact fi _

theorem small_term (hu : Uniform k H) (hb : B.card=k) (hk : 10 ≤ k) (_hj : 10 ≤ J)
    (hn : N=k*step) (_hs : 0<step) (hlo : (N:ℝ)/4 ≤ s) (hhi : s+3*J*step ≤ N) :
    E (fun r : V → Fin N =>
      let t := tick ∘ r
      bit (∃ x ∈ B, t x = s ∧ (∀ z ∈ B, z ≠ x → s < t z) ∧
        (group B t (s+J*step)).card < J ∧ ∃ S ∈ tails H B x, ∃ y,
        t y ≤ s+3*J*step ∧ ∀ z ∈ S, z ≠ y → t z ≤ s)) ≤
      (H.card:ℝ)/N * (1/4:ℝ)^(k-1) * (1+12*(J:ℝ)) * Real.exp (-(J:ℝ)/10) := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < B.card by omega)
  let label := name B ⟨v,hv⟩
  let f (A : Finset V) (b : B → Fin N) :=
    firstAt (label A) s b ∧ (band s (s+J*step) b).card ≤ J
  let g (A : Finset V) := oneLate (N := N) (tail B A) s (s+3*J*step)
  let Q (A : Finset V) (r : V → Fin N) :=
    f A (fun x => r x.val) ∧ g A (fun y => r y.val)
  have hq : s+J*step ≤ N := by rw [mul_assoc] at hhi; omega
  have hs : 0 < s := Nat.cast_pos (α := ℝ) |>.mp
    (by linarith [show (0:ℝ)<N by exact_mod_cast NeZero.pos N])
  refine (union_bound (I := partners H B) (Q := Q) ?_).trans ?_
  · rintro r ⟨x,hx,he,hm,hc,S,hS,y,hy,ht⟩
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hS
    obtain ⟨hA,hi⟩ := mem_filter.mp hA
    have hl : label A = ⟨x,hx⟩ := name_eq (x := ⟨x,hx⟩) hi _
    refine ⟨A,mem_filter.mpr ⟨hA,by rw [hi,card_singleton]⟩,?_,?_⟩
    · unfold f
      rw [hl]
      refine ⟨⟨he,fun z hz => hm z z.property (fun eq => (mem_erase.mp hz).1
        (Subtype.ext eq))⟩,?_⟩
      rw [← card_image_of_injective _ Subtype.val_injective]
      refine (card_le_card ?_).trans hc.le
      intro z hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      exact mem_filter.mpr ⟨u.property,(mem_filter.mp hu).2.2⟩
    · have early (z : Outside B) (hz : z ∈ tail B A) (hne : z.val ≠ y) :
          tick (r z.val) ≤ s :=
        ht _ (mem_erase.mpr ⟨fun h => z.property (h.symm ▸ hx),(mem_filter.mp hz).2⟩) hne
      by_cases hall : ∀ z ∈ tail B A, tick (r z.val) ≤ s
      · exact Or.inl hall
      push Not at hall
      obtain ⟨z,hz,hlate⟩ := hall
      have eq : z.val = y := Classical.byContradiction fun h => hlate.not_ge (early z hz h)
      refine Or.inr ⟨z,hz,⟨hlate,by change tick (r z.val) ≤ _; rw [eq]; exact hy⟩,?_⟩
      intro u hu
      exact early u (mem_erase.mp hu).2 fun e => (mem_erase.mp hu).1 (Subtype.ext (e.trans eq.symm))
  let c := (1/(N:ℝ)) * (1/4:ℝ)^(k-1) * (1+12*(J:ℝ)) * Real.exp (-(J:ℝ)/10)
  calc
    _ ≤ ∑ _A ∈ partners H B, c := by
      refine sum_le_sum fun A hA => ?_
      have hw : (tail B A).card = k-1 := by
        apply Nat.cast_injective (R := ℝ)
        rw [tail_width (by omega : 0 < k) hu A hA,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
      unfold Q
      rw [split_bit B (f A) (g A)]
      have hf := small_mask (label A) ((Fintype.card_coe B).trans hb) hs hq
      have hg := oneLate_bound (tail B A) hw hk hn hlo hhi
      refine (mul_le_mul hf hg (E_nn fun _ => bit_nn _) ((E_nn fun _ => bit_nn _).trans hf)).trans ?_
      have h := mul_le_mul_of_nonneg_left (small_density hk hn hq)
        (show 0 ≤ 1/(N:ℝ) * (1+12*(J:ℝ)) by positivity)
      rw [mul_pow] at h
      unfold c
      exact le_trans (le_of_eq (by ring)) (h.trans_eq (by ring))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hc : 0 ≤ c := by unfold c; positivity
      refine (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_le_card (filter_subset _ H))) hc).trans_eq ?_
      unfold c
      ring

end ErdosAsymptotic.Colour
