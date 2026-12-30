import Barrier.Rectangle

noncomputable section
namespace Barrier.Pack
open Finset Real Barrier.Matrix

theorem choose_block (r : ℕ) {a K ε : ℝ} (ha : 0 < a) (hK : 0 < K) (he : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ momentCap a K (r*k) < exp (ε*(k:ℝ)^2) := by
  let R : ℝ := (r:ℝ)+1
  have hR : 0 < R := by unfold R; positivity
  let M := 4*R^2/(a*ε)
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 (max (4*R*log M/ε) (2*(a+log K)/ε)))
  simp only [max_lt_iff] at hk
  obtain ⟨hk,h₁,h₂⟩ := hk
  rw [div_lt_iff₀ he] at h₁ h₂
  have hn : 0 < k := by exact_mod_cast (show (0:ℝ) < k by linarith)
  refine ⟨k,hn,?_⟩
  let N : ℝ := r*(k:ℝ)
  have hN : 0 ≤ N := by unfold N; positivity
  have hz : N+1 ≤ R*k := by unfold N R; linarith
  have hl : log ((N+1)/a) ≤ ε*k/(2*R) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < ((N+1)/a)/M by positivity)
    rw [log_div (by positivity) hM.ne',show ((N+1)/a)/M = (N+1)*ε/(4*R^2)
      by unfold M; field_simp] at h
    have hh : (N+1)*ε/(4*R^2) ≤ ε*k/(4*R) := by
      field_simp
      linarith
    have hl : log M < ε*k/(4*R) := by rw [lt_div_iff₀ (by positivity)]; linarith
    rw [show ε*k/(2*R) = 2*(ε*k/(4*R)) by field_simp; ring]
    linarith
  rw [momentCap,← Real.log_lt_log_iff (by positivity) (by positivity),
    log_mul (by positivity) hK.ne',log_mul (by positivity) (exp_pos a).ne',log_pow,log_exp,log_exp]
  push_cast
  change N * log ((N+1)/a) + a + log K < _
  have hmain := (mul_le_mul_of_nonneg_left hl hN).trans
    (mul_le_mul_of_nonneg_right (show N ≤ R*k by linarith) (by positivity))
  rw [show R*k*(ε*k/(2*R)) = ε*(k:ℝ)^2/2 by field_simp] at hmain
  linarith only [hmain,h₂,mul_lt_mul_of_pos_right hk (show 0 < ε*k by positivity)]

/-- Uniform continuity of sampling against bounded two-block cut errors.
The blocks can be one position and an entire word of the remaining positions. -/
theorem cut_control (s : ℕ) {a K ε : ℝ} (ha : 0 < a) (hK : 0 < K) (he : 0 < ε) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ {Z X Y : Type} [Fintype X] [Fintype Y] [Fintype Z]
      (μ : Law Z) (p : Channel Z X) (q : Channel Z Y) (g : X → Y → ℝ),
      (∀ z, q.energy z = p.energy z ^ s) →
      (μ.pair μ).avg (fun z => exp (3*a*p.energy z)) ≤ K →
      (∀ x y, |g x y| ≤ 1) → Cut p.base q.base g ζ → actual μ p q g < ε := by
  let t := min (1/2) (ε/6)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/2 := min_le_left _ _
  have h₀ : 3*t^2 ≤ t*ε/2 := by nlinarith [show t ≤ ε/6 from min_le_right _ _]
  obtain ⟨k,hk,hh⟩ := choose_block (1+s) ha hK (show 0 < t*ε/2 by positivity)
  refine ⟨small t (k*k),by unfold small; positivity,?_⟩
  intro Z X Y _ _ _ μ p q g hp hm hg hc
  have hx := compare μ p q g hg ht ht' k hc
  have eq (z) : (block p q k).energy z = p.energy z ^ ((1+s)*k) := by
    simp only [block,Channel.tensor_energy,Channel.power_energy,hp,← pow_mul,← pow_add,
      Nat.add_mul,one_mul]
  rw [show (block p q k).energy = _ from funext eq] at hx
  have hy := hx.trans_lt (mul_lt_mul_of_pos_right ((moment μ p _ ha hm).trans_lt hh)
    (exp_pos _))
  rw [← exp_add,exp_lt_exp] at hy
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ t*(k:ℝ)^2 by positivity)
  linarith only [hy,mul_le_mul_of_nonneg_right h₀ (sq_nonneg (k:ℝ))]

end Barrier.Pack
