import Barrier.Propagation

noncomputable section
namespace Barrier.Series
open Finset
variable {V Y : Type} [DecidableEq V] [Fintype V] [Fintype Y]
    (σ τ : Trial Y V)

theorem iterate {K R h ε : ℝ} (hK : 0 < K) (hR : 1 ≤ R) (he : 0 < ε)
    (hh : 0 ≤ h) (hs : 2*R*h ≤ 1/2) (m n : ℕ) (hn : n*h ≤ 1) :
    ∃ (M : ℕ) (δ : ℝ), m ≤ M ∧ 0 < δ ∧
      ∀ {V Y : Type} [DecidableEq V] [Fintype V] [Fintype Y] (σ τ : Trial Y V),
        Growth σ K R M → Growth τ K R M → Close σ τ (n*h) δ M → Close σ τ 0 ε m := by
  induction n with
  | zero => exact ⟨m,ε,le_rfl,he,fun _ _ _ _ h => by simpa using h⟩
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hn
    obtain ⟨l,t,hl,ht,hih⟩ := ih (by linarith)
    obtain ⟨d,δ,hd,hs'⟩ := step_size hK hR ht hh hs l
    refine ⟨l+d,δ,by omega,hd,?_⟩
    intro V Y _ _ _ σ τ h₁ h₂ hc
    rw [Nat.cast_succ,add_mul,one_mul] at hc
    apply hih σ τ (fun _ h' => h₁ _ (by omega)) (fun _ h' => h₂ _ (by omega))
    intro k hk f B hB hf
    have ha := shift σ τ d hh (show h ≤ n*h+h by have := mul_nonneg (Nat.cast_nonneg n) hh; linarith)
      hn hd.le hk hK.le hR f hB hf hc h₁ h₂
    rw [add_sub_cancel_right] at ha
    exact ha.trans (mul_le_mul_of_nonneg_left hs' hB)

omit [DecidableEq V] [Fintype V] [Fintype Y] in
theorem zero (f : Weight Y V) (z : Y × Finset V) (k : ℕ) :
    value k 0 f z = if z.2.card = k then f z.1 z.2 else 0 := by
  unfold value localSum
  rcases lt_trichotomy z.2.card k with h|h|h
  · simp [h.ne,powersetCard_eq_empty.mpr h]
  · have e : z.2.powersetCard k = {z.2} := by subst k; exact powersetCard_self _
    simp [e,h]
  · simp [h.ne',zero_pow (show z.2.card-k ≠ 0 by omega)]

omit [DecidableEq V] in
theorem truncate (f : Weight Y V) (hf : bounded f 1) (m : ℕ) (hm : 0 < m) :
    |σ.avg (fun z => f z.1 z.2) - ∑ k ∈ range m, coeff σ k 0 f| ≤ moment σ 1 / m := by
  unfold coeff moment
  rw [← Law.sum σ (range m) (fun z k => value k 0 f z),← Law.sub,div_eq_mul_inv,← Law.mul']
  refine (abs_avg σ _).trans (σ.mono fun z => ?_)
  simp only [zero,sum_ite_eq,mem_range,Nat.choose_one_right]
  split
  · rw [sub_self,abs_zero]; positivity
  · rename_i h
    rw [sub_zero,← div_eq_mul_inv]
    exact (hf _ _).trans ((one_le_div (by positivity)).mpr (Nat.cast_le.mpr (le_of_not_gt h)))

/-- Finite moment identification for arbitrary bounded functions of all
visible points. Only the first M moments are required of either law. -/
theorem identify {K R ε : ℝ} (hK : 0 < K) (hR : 1 ≤ R) (he : 0 < ε) :
    ∃ (M : ℕ) (δ : ℝ), 1 ≤ M ∧ 0 < δ ∧
      ∀ {V Y : Type} [DecidableEq V] [Fintype V] [Fintype Y] (σ τ : Trial Y V),
        Growth σ K R M → Growth τ K R M → Close σ τ 1 δ M →
        ∀ f : Weight Y V, bounded f 1 →
          |σ.avg (fun z => f z.1 z.2) - τ.avg (fun z => f z.1 z.2)| ≤ ε := by
  have hr : 0 < R := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (4*R)
  have hn' : (0:ℝ) < n := by linarith
  let h := 1/(n:ℝ)
  have hs : 2*R*h ≤ 1/2 := by
    unfold h; rw [← mul_div_assoc,div_le_iff₀ hn']; linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (K*R/(ε/3))
  have hm' : (0:ℝ) < m := lt_trans (by positivity) hm
  have hm₀ : 0 < m := by exact_mod_cast hm'
  have h₀ : n*h = 1 := mul_div_cancel₀ _ hn'.ne'
  obtain ⟨M,δ,hM,hd,h₁⟩ := iterate hK hR (show 0 < ε/3/m by positivity)
    (by unfold h; positivity) hs m n h₀.le
  rw [h₀] at h₁
  have hM' : 1 ≤ M := by omega
  refine ⟨M,δ,hM',hd,?_⟩
  intro V Y _ _ _ σ τ hσ hτ hc f hf
  let b (π₀ : Trial Y V) := ∑ k ∈ range m, coeff π₀ k 0 f
  have h₂ (π₀ : Trial Y V) (hπ : Growth π₀ K R M) :
      |π₀.avg (fun z => f z.1 z.2) - b π₀| ≤ ε/3 := by
    refine (truncate π₀ f hf m hm₀).trans ((div_le_iff₀ hm').mpr ?_)
    have hh := hπ 1 hM'
    rw [pow_one] at hh
    rw [div_lt_iff₀ (by positivity)] at hm
    linarith
  have h₃ : |b σ-b τ| ≤ ε/3 := by
    unfold b
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (1*(ε/3/m)) (fun k hk =>
      h₁ σ τ hσ hτ hc k (mem_range.mp hk).le f 1 zero_le_one hf)).trans_eq ?_
    rw [nsmul_eq_mul,card_range,one_mul,mul_div_cancel₀ _ hm'.ne']
  have hh := abs_sub_le (b σ) (b τ) (τ.avg (fun z => f z.1 z.2))
  rw [abs_sub_comm (b τ)] at hh
  refine (abs_sub_le _ (b σ) _).trans ?_
  linarith only [h₂ σ hσ,h₂ τ hτ,hh,h₃]

end Barrier.Series
