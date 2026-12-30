import Barrier.Predict

noncomputable section
namespace Barrier.Matrix
open Real

theorem subquadratic (s : ℕ) (a K ε : ℝ) (ha : 0 < a) (he : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ Law.syncLimit a K 1 (s+k+k) < ε*(k:ℝ)^2 := by
  let M := 48/(ε*a^2)
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (max ((s:ℝ)+1)
    (max (4*log M/(a*ε)) ((a+log K)/(a*ε))))
  obtain ⟨h₀,h₁,h₂⟩ := (show (s:ℝ)+1 < k ∧ 4*log M/(a*ε) < k ∧ (a+log K)/(a*ε) < k by
    simpa only [max_lt_iff] using hk)
  rw [div_lt_iff₀ (by positivity)] at h₁ h₂
  have hk' : (1:ℝ) ≤ k := by linarith
  refine ⟨k,by exact_mod_cast (show (0:ℝ) < k by linarith),?_⟩
  let t : ℝ := s+k+k
  have ht : t+1 ≤ 3*k := by unfold t; linarith
  have ht' : 0 ≤ t := by unfold t; positivity
  have hlog : log ((t+1)/a) ≤ (a*ε/3)*k := by
    have h := log_le_sub_one_of_pos (by positivity : 0 < ((t+1)/a)/M)
    rw [log_div (by positivity) hM.ne'] at h
    have eq : ((t+1)/a)/M = (t+1)*a*ε/48 := by unfold M; field_simp
    rw [eq] at h
    linarith only [h,h₁,show 0 ≤ a*ε*k by positivity,mul_le_mul_of_nonneg_right ht (mul_pos ha he).le]
  rw [Law.syncLimit,div_lt_iff₀ (by positivity),one_mul]
  push_cast
  change t * log ((t+1)/a) + a + log K < _
  have hmain := (mul_le_mul_of_nonneg_left hlog ht').trans
    (mul_le_mul_of_nonneg_right (show t ≤ 3*k from by linarith) (by positivity))
  linarith only [hmain,h₂,mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ (k:ℝ)*a*ε)]

def cut (U R B : ℝ) := (U+1)*(R+1)^2/B

theorem cutoff {R U B : ℝ} (hR : 0 ≤ R) (hU : 0 ≤ U) (hB : 0 < B) :
    0 < cut U R B ∧ U * (R * (R / cut U R B)^2) ≤ B^2 := by
  unfold cut
  refine ⟨by positivity,?_⟩
  field_simp
  nlinarith [show 0 ≤ U^2 * R^4 by positivity,show 0 ≤ U^2 * R^3 by positivity,
    show 0 ≤ U^2 * R^2 by positivity,show 0 ≤ U^2 * R by positivity,
    show 0 ≤ U * R^4 by positivity,show 0 ≤ U * R^3 by positivity,
    show 0 ≤ U * R^2 by positivity,show 0 ≤ U * R by positivity,
    show 0 ≤ R^3 by positivity,show 0 ≤ R^4 by positivity]

theorem threshold (s : ℕ) {a K c U R : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hR : 0 ≤ R) (hU : 0 ≤ U) :
    ∃ L : ℝ, 0 < L ∧ ∀ {X A V : Type} [Fintype A] [Fintype V] [Fintype X]
      (μ : Law X) (p : Channel X A) (q : Channel X V) (f : A → V → V → V → ℝ),
      (∀ z, p.energy z = q.energy z ^ s) → 0 < K →
      (μ.pair μ).avg (fun z => exp (3*a*q.energy z)) ≤ K →
      (μ.pair μ).avg (fun z => q.energy z^(s+3)) ≤ U →
      (μ.pair μ).avg (fun z => q.energy z^(s+4)) ≤ U →
      Trim f q.base L R → signal μ p q f < c := by
  obtain ⟨k,hk,hs⟩ := subquadratic s a K (c^2/(R+1)) ha (by positivity)
  let B := 1/(k:ℝ)^2
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨hL,hL'⟩ := cutoff hR hU hB
  refine ⟨cut U R B,hL,?_⟩
  intro X A V _ _ _ μ p q f hp hK hm h₃ h₄ ht
  by_contra! h
  have hb := predict_bound μ p q s k hp ha hK hm f ht hL hR hB.le h₃ h₄ hL' hc.le h
  rw [show (k:ℝ)^2*B = 1 from by unfold B; field_simp] at hb
  have hh := hb.trans_lt (mul_lt_mul_of_pos_left hs (by positivity))
  exact hh.ne (by field_simp)

end Barrier.Matrix
