import Barrier.Pad

noncomputable section
namespace Barrier.Array
open ErdosAsymptotic.Grid Finset Real
variable {V X : Type} [DecidableEq V] [Fintype V] [Fintype X]
    (μ : Law X) (E : X → Finset V) (J : Finset V) (q : Channel X V)

omit [Fintype X] [DecidableEq V] in
theorem word_mass {n D : ℝ} (hp : ∀ v ∈ J, q.base.p v = 1/(D*n^2))
    (hg : ∀ x, ∀ v ∈ J, q.g x v = (D*n)*member E v x) (s : ℕ) (w : Tuple V s)
    (h : ∀ v ∈ unpack s w, v ∈ J) :
    (channel q s).base.p w = (1/(D*n^2))^s ∧
    ∀ x, (channel q s).g x w = (D*n)^s * occurs E s w x := by
  induction s with
  | zero => simp [channel,occurs,unpack,bit]
  | succ s ih =>
    obtain ⟨t,v⟩ := w
    rw [unpack,List.forall_mem_cons] at h
    obtain ⟨h₁,h₂⟩ := ih t h.2
    constructor
    · change (channel q s).base.p t * q.base.p v = _
      rw [h₁,hp v h.1,pow_succ _ s]
    · intro x
      change (channel q s).g x t * q.g x v = _
      rw [h₂,hg x v h.1,next,pow_succ]
      ring

omit [DecidableEq V] in
theorem test_eq {n D : ℝ} (hn : 0 < n) (hD : 0 < D)
    (hp : ∀ v ∈ J, q.base.p v = 1/(D*n^2))
    (hg : ∀ x, ∀ v ∈ J, q.g x v = (D*n)*member E v x) (s : ℕ) (L : ℝ) :
    test μ q (fun v => v ∈ J) s (D^s*L) =
      D^s * tailSq μ E (fun v => v ∈ J) n s L := by
  unfold test tail squared Law.avg tailSq
  rw [mul_sum]
  apply sum_congr rfl
  intro w _
  by_cases h : valid (fun v => v ∈ J) s w
  · obtain ⟨h₁,h₂⟩ := word_mass E J q hp hg s w h.2
    have he : (channel q s).density μ w = (D*n)^s * inclusion μ E s w := by
      simp only [Channel.density,h₂,Law.mul,inclusion]
    simp only [h₁,he]
    have hiff : (D^s*L < (D*n)^s * inclusion μ E s w) = (L < n^s*inclusion μ E s w) := by
      rw [mul_pow,mul_assoc,mul_lt_mul_iff_right₀ (by positivity : 0 < D^s)]
    rw [hiff]
    have he' : (1/(D*n^2))^s * ((D*n)^s)^2 = D^s := by
      rw [← pow_mul,mul_comm s, pow_mul,← mul_pow]
      congr 1
      field_simp
    rw [mul_pow ((D*n)^s),← he']
    ring
  · simp only [h,false_and,bit_neg (by exact id : ¬ False),zero_mul,mul_zero]

theorem pad_exp {a K D : ℝ} (ha : 0 < a) (hD : 0 < D)
    (h : ∀ z, q.energy z ≤ D * common E z + 4)
    (hm : (μ.pair μ).avg (fun z => exp (a * common E z)) ≤ K) :
    (μ.pair μ).avg (fun z => exp (3*(a/(3*D))*q.energy z)) ≤ exp (4*a/D)*K := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (exp_pos _).le)
  rw [← Law.mul]
  refine Law.mono _ fun z => ?_
  rw [← exp_add,exp_le_exp]
  refine (mul_le_mul_of_nonneg_left (h z) (by positivity : 0 ≤ 3*(a/(3*D)))).trans_eq ?_
  field_simp
  ring

end Barrier.Array
