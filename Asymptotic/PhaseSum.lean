module
public import Asymptotic.Tilt

@[expose] public section
noncomputable section
namespace ErdosAsymptotic.Colour
open Finset Trial Grid Late Prefix

variable {V : Type} [Fintype V] [DecidableEq V]
  {H : Finset (Finset V)} {B : Finset V} {a j step N k : ℕ}

/-- Total contribution from one of the two stopping cases at a fixed j,
over a whole interval of possible minima. The interval starts at a+1.
Neither its length nor the palette size occurs in the upper bound. -/
theorem phase_sum (hu : Uniform k H) (hk : 2 ≤ k) (hb : B.card = k)
    (hj : 1 ≤ j) (hjk : j ≤ k) (hn : N = k*step) (hs : 0 < step)
    (n : ℕ) (hlo : (N:ℝ)/4 ≤ (a:ℝ)-j*step)
    (hv : 2*((univ : Finset (Outside B)).card:ℝ) ≤ (a:ℝ)+j*step+step)
    (hw : a+n+j*step+step < N)
    (hwin : (a:ℝ)+n+j*step+step ≤ N*(1/2+1/(j:ℝ))) (I : Bool) :
    let K := (k:ℝ)
    let shift := j*step+j*step+step
    (∑ i ∈ range n, E (fun r : V → Fin N => bit (phase H B (a+i+1) j step I r))) ≤
      (8 * 4800^3) * ((partners H B).card * envelope N k j I * factor j I / K^2 *
        (8*K*shift*(Real.log (K+threshold k j) - Real.log K) +
          16*((j:ℝ)+4*(12*j))*N + 96*(1+2*(12*(j:ℝ))^2)*N)) := by
  intro K shift
  let b : ℝ := a+(j:ℝ)*step+step
  let g (i : ℕ) := choices B N (a+i+1) j step I
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hj' : j*step ≤ a := by exact_mod_cast (show (j:ℝ)*step ≤ a by linarith)
  have he (i : ℕ) : b+i+1 = ((a+i+1+j*step+step:ℕ):ℝ) := by
    unfold b
    push_cast
    ring
  have hd (i : ℕ) : b+i+1-shift = ((a+i+1-j*step:ℕ):ℝ) := by
    rw [Nat.cast_sub (show j*step ≤ a+i+1 by omega)]
    unfold b shift
    push_cast
    ring
  have width (A : Finset V) (hA : A ∈ partners H B) : (tail B A).card = k-1 := by
    have h := tail_width (by omega : 0 < k) hu A hA
    exact Nat.cast_injective (R := ℝ) (h.trans (Nat.cast_sub (by omega : 1 ≤ k) |>.trans
      (by rw [Nat.cast_one]) : ((k-1:ℕ):ℝ) = k-1).symm)
  have hh : 0 < threshold k j := by unfold threshold; positivity
  have hm : 0 ≤ envelope N k j I := by unfold envelope momentCost; positivity
  have hp : 0 ≤ factor j I := by unfold factor; positivity
  have hcap (i : ℕ) (hi : i < n) : g i * ((b+i+1)/N)^(k-1) ≤ envelope N k j I := by
    rw [he]
    exact choices_density B hb (by omega) hn (by omega) hj (by omega) I
  have hshift : (shift:ℝ) ≤ b := by
    have hjs : (j:ℝ)*step ≤ a := by exact_mod_cast hj'
    unfold shift b
    push_cast
    linarith
  have hbn : b+n ≤ (N:ℝ) := by
    have h : (a:ℝ)+n+j*step+step ≤ N := by exact_mod_cast hw.le
    unfold b
    linarith
  have hmain := charge_sum_grid univ (partners H B) (tail B)
    (fun _ _ => subset_univ _) width hk' (Nat.cast_nonneg j) hh
    (by positivity : 0 ≤ 12*(j:ℝ)) hp hm n shift hshift hv hbn hN g
    (fun _ _ => E_nn fun _ => sum_nonneg fun _ _ => bit_nn _) hcap
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmain (by norm_num : (0:ℝ) ≤ 8*4800^3))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hin := mem_range.mp hi
  have hr : (i:ℝ)+1 ≤ n := by exact_mod_cast hin
  have hlo' : (N:ℝ)/4 ≤ ((a+i+1:ℕ):ℝ)-j*step := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hwin' : ((a+i+1:ℕ):ℝ)+j*step+step ≤ N*(1/2+1/(j:ℝ)) := by push_cast; linarith
  rw [hd,he]
  exact phase_estimate hu hk hb hj hjk hn hs hlo' (by omega) hwin' I

def exceptional (H : Finset (Finset V)) (a b J step : ℕ) (t : V → ℕ) : Prop :=
  ¬ Function.Injective t ∨
  (∃ A ∈ H, ∀ y ∈ A, t y ≤ a + 30*J*step) ∨
  (∃ A ∈ H, ∀ y ∈ A, b < t y + 20*J*step) ∨
  (∃ B ∈ H, ∃ x ∈ B, (∀ y ∈ B, t x ≤ t y) ∧
    a + 20*J*step < t x ∧ t x + 20*J*step ≤ b ∧
    ((∃ A ∈ H, (∀ z ∈ A, t z ≤ t x + 3*J*step) ∧ 1 < (A ∩ B).card) ∨
      Terminal H B t (t x) J step))

/-- The only probability outside the fixed-step sums is the explicit
collision, endpoint, multiple-intersection and terminal error. -/
theorem bad_cover {b J : ℕ} [NeZero N] (bad : ¬ PropertyB H)
    (hs : 0 < step) (hJ : 10 ≤ J) :
    1 ≤ E (fun r : V → Fin N => bit (exceptional H a b J step (tick ∘ r))) +
      ∑ B ∈ H, ∑ j ∈ Icc 10 J, ∑ I : Bool, ∑ i ∈ range (b - 20*J*step - a),
        E (fun r : V → Fin N => bit (phase H B (a+i+1) j step I r)) := by
  let err (r : V → Fin N) := exceptional H a b J step (tick ∘ r)
  have he : E (fun r => bit (err r)) + E (fun r => bit (¬err r)) = 1 := by
    rw [← E_add]
    refine Eq.trans (congrArg E (show (fun r => bit (err r) + bit (¬err r)) =
      fun _ => (1:ℝ) from ?_)) (E_const _)
    funext r
    by_cases h : err r <;> simp [bit,h]
  refine he.symm.trans_le (add_le_add le_rfl ?_)
  let event (B : Finset V) (j : ℕ) (I : Bool) (i : ℕ) (r : V → Fin N) :=
    phase H B (a+i+1) j step I r
  let n := b-20*J*step-a
  let P (B : Finset V) (j : ℕ) (I : Bool) (r : V → Fin N) := ∃ i ∈ range n, event B j I i r
  let Q (B : Finset V) (j : ℕ) (r : V → Fin N) := ∃ I : Bool, P B j I r
  let R (B : Finset V) (r : V → Fin N) := ∃ j ∈ Icc 10 J, Q B j r
  refine (union_bound (I := H) (Q := R) ?_).trans (sum_le_sum fun B _ => ?_)
  · intro r hr
    unfold err exceptional at hr
    push Not at hr
    obtain ⟨inj,lo,hi,h⟩ := hr
    obtain ⟨B,hB,x,hx,hmin,hl,hu,hcase⟩ :=
      stop bad inj hs hJ lo hi (fun B hB x hx hm hl hu => (h B hB x hx hm hl hu).1)
    have ht := (h B hB x hx hmin hl hu).2
    obtain ⟨j,hj,hj',I,L,Y,tr,cond⟩ := hcase.resolve_left ht
    refine ⟨B,hB,j,mem_Icc.mpr ⟨hj,hj'⟩,I,tick (r x)-a-1,?_,?_⟩
    · rw [mem_range]; unfold n; simp only [Function.comp_apply] at hl hu; omega
    unfold event
    simp only [Function.comp_apply] at hl
    rw [show a+(tick (r x)-a-1)+1 = tick (r x) by omega]
    exact phase_of_stop inj hx hmin tr cond
  · refine (union_bound (I := Icc 10 J) (Q := Q B) (fun _ h => h)).trans (sum_le_sum fun j _ => ?_)
    refine (union_bound (I := univ) (Q := P B j) ?_).trans (sum_le_sum fun I _ => ?_)
    · rintro r ⟨I,hI⟩
      exact ⟨I,mem_univ _,hI⟩
    exact union_bound (I := range n) (Q := event B j I) fun _ h => h

end ErdosAsymptotic.Colour
