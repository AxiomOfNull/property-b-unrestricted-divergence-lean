module
public import Asymptotic.Parameters
public import Asymptotic.EmptyTrace

@[expose] public section
noncomputable section
namespace ErdosAsymptotic.Colour
open Finset Grid Real Late

variable {V : Type} [Fintype V] [DecidableEq V] {k N step J a b : ℕ} [NeZero N]
    {H : Finset (Finset V)}

omit [DecidableEq V] in
/-- Both endpoint intervals have length at most half the grid minus
70 window widths. This absorbs the full edge count. -/
private theorem endpoint_cost (cfg : Setup k (Fintype.card V) N step J a b)
    (hs : (H.card:ℝ) ≤ scale k) :
    H.card * ((((a+30*J*step:ℕ):ℝ)/N)^k) ≤ (1/8:ℝ) := by
  have hk : (10:ℝ) ≤ k := by exact_mod_cast cfg.hk
  have hj : (10:ℝ) ≤ J := by exact_mod_cast cfg.hj
  have hk0 : (0:ℝ) < k := by linarith
  have hN : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have hn : (N:ℝ) = k*step := by exact_mod_cast cfg.hn
  have ha : 2*(a:ℝ)+200*J*step = N := by exact_mod_cast cfg.ha
  have he : 2 * (((a+30*J*step:ℕ):ℝ)/N) = -(140*(J:ℝ))/k+1 := by
    push_cast
    field_simp
    rw [hn]
    rw [hn] at ha
    linarith [congrArg (fun x : ℝ => x*k) ha]
  have hp := pow_le_pow_left₀ (by positivity) (he.trans_le (add_one_le_exp _)) k
  rw [mul_pow, ← exp_natCast_mul,mul_div_cancel₀ _ hk0.ne'] at hp
  have hsq : sqrt k ≤ (k:ℝ) := by
    nlinarith [sq_sqrt hk0.le]
  refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
  unfold scale
  rw [mul_right_comm]
  refine (mul_le_mul hp (hsq.trans cfg.size) (sqrt_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add,show -(140*(J:ℝ))+40*J = -(100*J) by ring,exp_neg,
    inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith [add_one_le_exp (100*(J:ℝ))]

theorem endpoints (hu : Uniform k H) (cfg : Setup k (Fintype.card V) N step J a b)
    (hs : (H.card:ℝ) ≤ scale k) :
    E (fun r : V → Fin N => bit (∃ A ∈ H, ∀ y ∈ A, tick (r y) ≤ a+30*J*step)) +
      E (fun r : V → Fin N => bit (∃ A ∈ H, ∀ y ∈ A, b < tick (r y)+20*J*step)) ≤ 1/4 := by
  let y := a+30*J*step
  let z := N-y
  have ha := cfg.ha
  have hb := cfg.hb
  rw [Nat.mul_assoc 200] at ha hb
  have hy : y ≤ N := by unfold y; rw [Nat.mul_assoc 30]; omega
  have hz : z ≤ N := Nat.sub_le _ _
  have cutoff (u : ℕ) (h : b < u+20*J*step) : z < u := by
    rw [Nat.mul_assoc 20] at h
    unfold z y
    rw [Nat.mul_assoc 30]
    omega
  have hcost : H.card * ((y:ℝ)/N)^k ≤ 1/8 := endpoint_cost cfg hs
  refine le_trans (add_le_add ?_ ?_) (show (1:ℝ)/8+1/8 ≤ 1/4 by norm_num)
  · refine (cover_cost H (fun A (r : V → Fin N) => ∀ x ∈ A, tick (r x) ≤ y)
      _ (fun _ h => h) ?_).trans hcost
    intro A hA
    rw [Discard.early A hy,hu A hA]
  · refine (cover_cost H (fun A (r : V → Fin N) => ∀ x ∈ A, z < tick (r x))
      _ ?_ ?_).trans hcost
    · rintro r ⟨A,hA,h⟩
      exact ⟨A,hA,fun x hx => cutoff _ (h x hx)⟩
    intro A hA
    have he : 1-z/(N:ℝ) = y/(N:ℝ) := by
      have hN : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
      unfold z
      rw [Nat.cast_sub hy,sub_div,div_self hN.ne',sub_sub_cancel]
    rw [Discard.late A hz,hu A hA,he]

end ErdosAsymptotic.Colour
