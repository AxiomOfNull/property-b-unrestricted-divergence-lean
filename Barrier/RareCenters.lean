import Barrier.Restriction

noncomputable section
namespace Barrier.Restrict
open Real Finset ErdosAsymptotic.Grid
variable {I X : Type} [Fintype I] {b η : ℝ}

theorem terminal (g : X → Node I) (rank : X → ℕ) (done : X → Prop)
    (he : 0 < η) (he' : η ≤ 1/2) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (next : ∀ i, ¬ done i → ∃ p l r z, rank p < rank i ∧ rank l < rank i ∧ rank r < rank i ∧
      Step η b z (g i) (g p) (g l) (g r))
    (i : X) (x v : ℝ) (hv : 0 ≤ v) :
    ∃ j y u, done j ∧ 0 ≤ u ∧ score b (g j) y u ≤ score b (g i) x v := by
  induction i using WellFounded.induction (measure rank).wf generalizing x v with
  | h i ih =>
    by_cases h : done i
    · exact ⟨i,x,v,h,hv,le_rfl⟩
    obtain ⟨p,l,r,z,hp,hl,hr,hstep⟩ := next i h
    rcases descent hstep he he' hb hb' x v with hh|hh|hh
    · obtain ⟨j,y,u,h₀,h₁,h₂⟩ := ih p hp x v hv
      exact ⟨j,y,u,h₀,h₁,h₂.trans hh⟩
    · obtain ⟨j,y,u,h₀,h₁,h₂⟩ := ih l hl (x-z) (v+z^2) (by positivity)
      exact ⟨j,y,u,h₀,h₁,h₂.trans hh⟩
    obtain ⟨j,y,u,h₀,h₁,h₂⟩ := ih r hr (x+z) (v+z^2) (by positivity)
    exact ⟨j,y,u,h₀,h₁,h₂.trans hh⟩

def rare (s : Side I) (k : ℝ) := ∑ i, s.w i * bit (k ≤ s.marks i)

theorem cost (s : Side I) (x v b : ℝ) :
    exp (x-2*v) ≤ hedge b s x v :=
  le_mul_of_one_le_right (exp_pos _).le (le_add_of_nonneg_right
    (sum_nonneg fun i _ => mul_nonneg (s.nn i) (exp_pos _).le))

theorem tail (s : Side I) {B x v : ℝ} (hb : 0 ≤ b) (h : hedge b s x v ≤ B)
    (h' : exp (-x-2*v) ≤ B) (hv : v ≤ B) (k : ℝ) :
    rare s k ≤ B * exp (5*B-b*k) := by
  have hx : -x+2*v ≤ 5*B := by linarith only [hv,h',(add_one_le_exp (-x-2*v))]
  have hp : rare s k * exp (b*k) ≤ premium b s := by
    rw [rare,sum_mul,premium]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : k ≤ s.marks i
    · rw [bit_pos hi,mul_one]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi hb)) (s.nn _)
    rw [bit_neg hi,mul_zero,zero_mul]
    exact mul_nonneg (s.nn _) (exp_pos _).le
  have hh : rare s k * exp (b*k) * exp (-5*B) ≤ B := by
    rw [mul_comm]
    refine le_trans ?_ h
    exact mul_le_mul (exp_le_exp.mpr (by linarith))
      (hp.trans (le_add_of_nonneg_left zero_le_one))
      (mul_nonneg (sum_nonneg fun i _ => mul_nonneg (s.nn i) (bit_nn _)) (exp_pos _).le)
      (exp_pos _).le
  apply le_of_mul_le_mul_right _ (exp_pos (b*k))
  apply le_of_mul_le_mul_right _ (exp_pos (-5*B))
  rwa [mul_assoc B,← exp_add,mul_assoc B,← exp_add,
    show 5*B-b*k+b*k+-5*B = 0 by ring,exp_zero,mul_one]

theorem insured (s : Node I) {B x v : ℝ} (hb : 0 ≤ b) (hv : 0 ≤ v) (hB : B < 3)
    (h : score b s x v ≤ B) :
    total s.pos < 1 ∧ total s.neg < 1 ∧ s.extra ≤ B ∧
    ∀ k, rare s.pos k ≤ B*exp (5*B-b*k) ∧ rare s.neg k ≤ B*exp (5*B-b*k) := by
  have hq (S : Side I) (hs : total S ≤ 2) : 0 ≤ credit S ∧ (credit S < 3 → total S < 1) := by
    have hn : 0 ≤ total S := sum_nonneg fun i _ => S.nn _
    unfold credit
    refine ⟨mul_nonneg (by linarith) hn,?_⟩
    intro h
    by_contra! hh
    nlinarith
  obtain ⟨hp,hp'⟩ := hq _ s.bound
  obtain ⟨hn,hn'⟩ := hq _ s.bound'
  have he := s.nonneg
  have h₁ := cost s.pos x v b
  have h₂ := cost s.neg (-x) v b
  have hh := (exp_pos _).le.trans h₁
  have hh' := (exp_pos _).le.trans h₂
  unfold score fuel at h
  have ha : hedge b s.pos x v ≤ B := by linarith
  have hc : hedge b s.neg (-x) v ≤ B := by linarith
  exact ⟨hp' (by linarith),hn' (by linarith),by linarith,fun k =>
    ⟨tail _ hb ha (h₂.trans hc) (by linarith) k,
     tail _ hb hc (by rw [neg_neg];exact h₁.trans ha) (by linarith) k⟩⟩

end Barrier.Restrict
