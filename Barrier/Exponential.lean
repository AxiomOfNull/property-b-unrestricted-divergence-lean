import Barrier.Packing
noncomputable section
namespace Barrier.Pack
open Finset Real Function
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I]
    (p : Law X) (q : Law Y) (g : X → Y → ℝ)

def base (I : Type) [Fintype I] [DecidableEq I] := (p.iid I).pair (q.iid I)

theorem cut_exp {ζ t : ℝ} (hg : ∀ x y, |g x y| ≤ 1) (hc : Cut p q g ζ)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (i j : I) (T : Finset (I × I)) (he : (i,j) ∉ T) :
    (base p q I).avg (fun z => g (z.1 i) (z.2 j) * exp (t * W g T z.1 z.2)) ≤
      ζ*exp T.card*exp T.card := by
  unfold base
  rw [Law.pair_avg, Law.refresh_pair p q i j
    (fun u v => g (u i) (v j)*exp (t*W g T u v))]
  simp only [update_self]
  exact (Law.mono _ (fun u => (Law.mono _ (cut_insert p q g hg hc ht ht' i j T he u)).trans_eq
    (Law.const _ _))).trans_eq (Law.const _ _)

theorem one_factor {t u w : ℝ} (hu : |u| ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    exp (t*(u+w)) ≤ (1+2*t^2)*exp (t*w) + t*(u*exp (t*w)) := by
  rw [mul_add,exp_add,← mul_assoc t u,← add_mul]
  refine mul_le_mul_of_nonneg_right ((quadratic ?_).trans ?_) (exp_pos _).le
  · exact (mul_le_of_le_one_right ht ((le_abs_self _).trans hu)).trans ht'
  · have h : u^2 ≤ 1 := by nlinarith [sq_abs u,abs_nonneg u]
    rw [mul_pow]; nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg t)]

def small (t : ℝ) (N : ℕ) := t / exp (N:ℝ) / exp (N:ℝ)

/-- The rectangular case of E21. The two coordinate blocks are sampled
with replacement. All factors except the new one split after refresh. -/
theorem mgf {t : ℝ} (hg : ∀ x y, |g x y| ≤ 1) (ht : 0 < t) (ht' : t ≤ 1/2)
    (N : ℕ) (hc : Cut p q g (small t N)) (T : Finset (I × I)) (hT : T.card ≤ N) :
    (base p q I).avg (fun z => exp (t * W g T z.1 z.2)) ≤ exp (3*t^2*T.card) := by
  induction T using Finset.induction_on with
  | empty => simp [W]
  | @insert e T he ih =>
    obtain ⟨i,j⟩ := e
    rw [card_insert_of_notMem he] at hT ⊢
    have hT' : T.card ≤ N := by omega
    have hm := ih hT'
    have hx := cut_exp p q g hg hc ht.le (by linarith) i j T he
    have hu : small t N * exp T.card * exp T.card ≤ t := by
      have hh : exp T.card ≤ exp N := exp_le_exp.mpr (Nat.cast_le.mpr hT')
      calc
        _ ≤ small t N * exp N * exp N := by unfold small; gcongr
        _ = t := by unfold small; field_simp
    have h := (base p q I).mono (fun z => one_factor (w := W g T z.1 z.2)
      (hg (z.1 i) (z.2 j)) ht.le ht')
    rw [Law.add,Law.mul,Law.mul] at h
    have e (z : (I → X) × (I → Y)) : W g (insert (i,j) T) z.1 z.2 =
        g (z.1 i) (z.2 j) + W g T z.1 z.2 := sum_insert he
    simp_rw [e]
    refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left hm (by positivity))
      (mul_le_mul_of_nonneg_left (hx.trans hu) ht.le)).trans ?_)
    rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,exp_add]
    have h₁ : 1 ≤ exp (3*t^2*T.card) := one_le_exp (by positivity)
    linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg t),
      mul_le_mul_of_nonneg_left (add_one_le_exp (3*t^2)) (exp_pos (3*t^2*T.card)).le]

end Barrier.Pack
