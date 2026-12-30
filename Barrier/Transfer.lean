import Barrier.Testing
noncomputable section
namespace Barrier.Series
open Finset Real ErdosAsymptotic.Grid
variable {V X Y : Type} [Fintype X] [Fintype V] [Fintype Y] [DecidableEq V]
    (μ : Law X) (E : X → Finset V) (τ : Law (Finset V)) (π₀ : Law Y) (J : Y → Finset V)

omit [DecidableEq V] in
theorem zero_error : Array.error μ E τ 0 = 0 := by
  refine sum_eq_zero fun w _ => ?_
  have he {U : Type} (F : U → Finset V) : Array.occurs F 0 w = fun x => 1 := by
    funext x
    simp [Array.occurs,unpack,bit]
  simp [Array.inclusion,he]

def radius (a : ℝ) := max 1 (1/a)
def precision (K R δ : ℝ) (m : ℕ) := δ^2/(K*R^m)

theorem radius_pos (a : ℝ) : 1 ≤ radius a := le_max_left _ _

theorem accurate {K a δ : ℝ} (hK : 0 < K) (ha : 0 < a) (hδ : 0 ≤ δ)
    (hh : SelfBound π₀ J a K) (m : ℕ)
    (he : ∀ i < m, Array.error μ E τ (i+1) ≤ precision K (radius a) δ m) :
    Close (observation μ E π₀ J) (observation τ id π₀ J) 1 δ m := by
  let R := radius a
  have hr := radius_pos a
  have hr' : 0 < R := lt_of_lt_of_le zero_lt_one hr
  intro k hk f B hB hf
  have hb : (∑ A ∈ (univ : Finset V).powersetCard k, hit π₀ J A^2) ≤ K*R^m := by
    refine (self_moment π₀ J ha hh _).trans (mul_le_mul_of_nonneg_left ?_ hK.le)
    exact (pow_le_pow_left₀ (by positivity) (le_max_right (1:ℝ) (1/a)) k).trans
      (pow_le_pow_right₀ hr hk)
  have hi : Array.error μ E τ k ≤ δ^2/(K*R^m) := by
    cases k with
    | zero => rw [zero_error]; positivity
    | succ i => exact he i hk
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  refine (weighted_error μ E τ π₀ J k f hf).trans ((mul_le_mul
    (mul_le_mul_of_nonneg_right hb (sq_nonneg B)) hi ?_ (by positivity)).trans_eq ?_)
  · unfold Array.error; exact sum_nonneg fun _ _ => mul_nonneg (bit_nn _) (sq_nonneg _)
  · field_simp

omit [DecidableEq V] in
theorem growth_other (σ τ : Trial Y V) {K R δ : ℝ} (hr : 1 ≤ R) (hd : δ ≤ 1) (m : ℕ)
    (hc : Close σ τ 1 δ m) (hg : Growth σ K R m) :
    Growth τ (K+1) R m := by
  intro k hk
  let f : Weight Y V := fun _ _ => 1
  have he (ν : Trial Y V) : coeff ν k 1 f = moment ν k := by
    unfold coeff value localSum moment
    simp [f,card_powersetCard]
  have h := hc k hk f 1 zero_le_one (fun _ _ => by norm_num)
  rw [he,he,one_mul] at h
  linarith only [(abs_le.mp h).1,hg k hk,hd,one_le_pow₀ hr (n := k)]

theorem growth {K a : ℝ} (hK : 0 < K) (ha : 0 < a)
    (h₁ : SelfBound μ E a K) (h₂ : SelfBound π₀ J a K) (m : ℕ) :
    Growth (observation μ E π₀ J) K (radius a) m := by
  intro k _
  exact (cross_moment μ E π₀ J ha hK.le h₁ h₂ k).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_max_right _ _) k) hK.le)

/-- Uniform mixed-test comparison. The anchor may encode an entire
correlated tuple of list rows and extra labels. -/
theorem transfer {K a ε : ℝ} (hK : 0 < K) (ha : 0 < a) (he : 0 < ε) :
    ∃ (m : ℕ) (e : ℝ), 0 < e ∧ ∀ {V X Y : Type} [Fintype X] [Fintype V] [Fintype Y]
      [DecidableEq V] (μ : Law X) (E : X → Finset V) (τ : Law (Finset V))
      (π₀ : Law Y) (J : Y → Finset V),
      SelfBound μ E a K → SelfBound π₀ J a K →
      (∀ i < m, Array.error μ E τ (i+1) ≤ e) →
      ∀ f : Weight Y V, bounded f 1 →
      |π₀.avg (fun y => μ.avg (fun x => f y (E x ∩ J y))) -
        π₀.avg (fun y => τ.avg (fun s => f y (s ∩ J y)))| ≤ ε := by
  obtain ⟨m,δ,_,hd,h⟩ := identify (show 0 < K+1 by positivity) (radius_pos a) he
  let t := min 1 δ
  have ht : 0 < t := by unfold t; positivity
  have hr : 0 < radius a := lt_of_lt_of_le zero_lt_one (radius_pos a)
  refine ⟨m,precision K (radius a) t m,by unfold precision; positivity,?_⟩
  intro V X Y _ _ _ _ μ E τ π₀ J h₁ h₂ h₃ f hf
  have hc := accurate μ E τ π₀ J hK ha ht.le h₂ m h₃
  have hg := growth μ E π₀ J hK ha h₁ h₂ m
  have hu := growth_other _ _ (radius_pos a) (show t ≤ 1 from min_le_left _ _) m hc hg
  have hh := h (observation μ E π₀ J) (observation τ id π₀ J)
    (fun k hk => (hg k hk).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) hu
    (fun k hk g B hb hb' => (hc k hk g B hb hb').trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)) f hf
  rw [observed,observed] at hh
  exact hh

end Barrier.Series
