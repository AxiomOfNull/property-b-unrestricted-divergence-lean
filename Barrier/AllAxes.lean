import Barrier.Replace

noncomputable section
namespace Barrier.Channel
open Real
variable {V X : Type} [Fintype V] [Fintype X] (q : Channel X V) (P : V → ℕ) (μ : Law X)

def cap (μ : Law X) (M : ℝ) (u : X → ℝ) := min (μ.avg u) M

theorem last_bound (k : ℕ) {M : ℝ} (hM : 0 < M) :
    q.last P k (cap μ M) ≤ 4 * M^2 *
    q.space.loss (channel q k).base P (clipped μ q (channel q k) M) := by
  let f := clipped μ q (channel q k) M
  let h (w : Tuple V k) v := q.space.mean P f v w
  let g (w : Tuple V k) v := (f v w - h w v)^2
  have he (w : Tuple V k) (v : V) :
      q.obs (k+1) (cap μ M) (w,v) = M*f v w := by
    have ha : (channel q (k+1)).density μ (w,v) = (q.tensor (channel q k)).density μ (v,w) := by
      unfold density
      congr 1
      funext x
      exact mul_comm _ _
    change min ((channel q (k+1)).density μ (w,v)) M = _
    unfold f clipped
    rw [ha,mul_min_of_nonneg _ _ hM.le,mul_one,mul_div_cancel₀ _ hM.ne']
  have h₁ (w : Tuple V k) (v : V) :
      (q.space.part P v).avg (fun u => (M*f v w - M*f u w)^2) ≤
      2*M^2*(g w v + (q.space.part P v).avg (g w)) := by
    rw [← Law.const (q.space.part P v) (g w v),← Law.add,← Law.mul]
    unfold Law.avg
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases hu : P u = P v
    · apply mul_le_mul_of_nonneg_left _ (Law.nn _ _)
      have hh : h w u = h w v := q.space.measurable P f (Base.self_refines _) w _ _ hu
      unfold g
      simp only [hh]
      linarith only [mul_le_mul_of_nonneg_left (triangle (f v w) (h w v) (f u w)) (sq_nonneg M)]
    · simp [Base.part,hu]
  have h₂ (w : Tuple V k) :
      q.base.avg (fun v => (q.space.part P v).avg (fun u => (M*f v w-M*f u w)^2))
        ≤ 4*M^2*q.base.avg (g w) := by
    refine (q.base.mono (h₁ w)).trans_eq ?_
    rw [Law.mul,Law.add,show q.base.avg (fun v => (q.space.part P v).avg (g w)) = _ from
      q.space.stable P (g w)]
    change 2*M^2*(q.base.avg (g w)+q.base.avg (g w)) = _
    ring
  unfold last
  simp_rw [he]
  refine (Law.mono _ h₂).trans_eq ?_
  rw [Law.mul,Law.commute _ q.base g]
  rfl

def smoothLoss (k : ℕ) (M : ℝ) := q.space.loss (channel q k).base P (clipped μ q (channel q k) M)

theorem smoothed (k : ℕ) {M : ℝ} (hM : 0 < M) :
    q.total P (k+1) (cap μ M) ≤ 4^k * (4 * M^2 * q.smoothLoss P μ k M) :=
  (total_bound _ _ _ _).trans (mul_le_mul_of_nonneg_left (last_bound _ _ _ _ hM) (by positivity))

/-- One partition for every order through m, simultaneously. -/
theorem simultaneous_smoothing (m : ℕ) {a K : ℝ} (ha : 0 < a) (hK : 0 < K)
    (ε M : ℕ → ℝ) (he : ∀ i, 0 < ε i) (hM : ∀ i, 0 < M i) :
    ∃ B : ℕ, 0 < B ∧ ∀ {X V : Type} [Fintype X] [Fintype V]
      (μ : Law X) (q : Channel X V),
      (μ.pair μ).avg (fun z => exp (3*a*q.energy z)) ≤ K →
      ∀ (P : V → ℕ) (N : ℕ), (∀ x, P x < N) →
      ∃ Q : V → ℕ, (∀ x, Q x < B*N) ∧ Base.Refines P Q ∧
        ∀ i < m, q.smoothLoss Q μ i (M i) ≤ ε i := by
  induction m with
  | zero =>
    exact ⟨1,one_pos,fun _ _ _ P _ hP => ⟨P,by simpa,Base.self_refines P,
      fun _ hi => (Nat.not_lt_zero _ hi).elim⟩⟩
  | succ m ih =>
    obtain ⟨A,hA,h⟩ := ih
    obtain ⟨B,hB,h'⟩ := compact_axis m ha hK (he m) (hM m)
    refine ⟨B*A,by positivity,?_⟩
    intro X V _ _ μ q hm P N hP
    obtain ⟨P',hp',hr,h₀⟩ := h μ q hm P N hP
    obtain ⟨Q,hq,hr',h₁⟩ := h' μ q (channel q m) (channel_energy _ _) hm P' _ hp'
    refine ⟨Q,by rw [mul_assoc]; exact hq,Base.chain hr hr',?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h₂
    · exact h₁
    · exact (q.space.decrease _ _ _ hr').trans (h₀ i h₂)

end Barrier.Channel
