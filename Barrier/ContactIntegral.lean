import Barrier.RankFrame

noncomputable section
namespace Barrier.Rows
open Finset ErdosAsymptotic.Grid
open scoped Classical
variable {V R ι : Type} [Fintype V] [DecidableEq V] {D : ℕ} [NeZero D]
    (M : System V (Fin D) R) (F : Finset V)

open Triples Plant
variable {r b : V → ℕ} {n Q H e : ℝ} {L : ℕ} {hn : 0 < velocity r F}

open ErdosAsymptotic.Colour
variable {s t u j : ℕ}

/-- Weighted ordinary, restricted, or fourth-slot count on a deterministic
set of stops. Distinct row indices are retained even if their sets coincide. -/
theorem contact_integral (ht : Band M b r L)
    (hgrid : 200*(∑ v, (r v:ℝ)) ≤ D)
    (hp : 0 < n) (hw : n ≤ velocity r F)
    (hq : 0 < Q) (hh : 0 ≤ H) (hb : 1 ≤ e) (he : n ≤ Q*H)
    (T : Finset ℕ) (Z : ℕ → Frame) (m : ℝ)
    (hz : ∀ k ∈ T, (Z k).Valid L ∧ (Z k).w = k+1 ∧
      100*width (Z k).d (Z k).w*n ≤ e*D ∧ CoverRate M F r n e H m (Z k).c (Z k).w)
    (W : V × R → ℝ) (hn : ∀ i ∈ pairs M F, 0 ≤ W i)
    (hc : ∀ i ∈ pairs M F, ∀ k ∈ T, (Z k).cost M F r * exterior M (k+1) (resid M F i) * D ≤ W i) :
    (∑ k ∈ T, pr ((Z k).event M F r))*n^2 ≤
      288*H*e^2*(Real.log (n+Q)-Real.log n+2)*(∑ i ∈ pairs M F, (r i.1:ℝ)*W i) := by
  let hv := hp.trans_le hw
  let p := contactPlan M F r hv n Q H e
  have ha : p.Valid := valid_plan M F r hp hw hq hh hb he
  let q k := if k ∈ T then (Z k).cost M F r else 0
  have hD : (0:ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have h₁ (k) (hk : k ∈ T) := (Z k).price M F ht hv n Q H e (hz k hk).1
  have h₂ (k) (_ : k < L) : 0 ≤ q k := by
    by_cases hk : k ∈ T
    · simpa only [q,if_pos hk] using (h₁ k hk).1
    simp [q,hk]
  have h₃ (i) (hi : i ∈ pairs M F) (k) (hk : k < L) :
      q k * pr (fun y => p.A i ⊆ mask p.time (k+1) y) * D ≤ W i := by
    by_cases hm : k ∈ T
    · rw [show q k = _ from if_pos hm]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (exterior_bound M (k+1) (resid M F i)) (h₁ k hm).1)
          (Nat.cast_nonneg _)).trans (hc i hi k hm)
    simp [q,hm,hn i hi]
  refine le_trans ?_ (p.integrate (pairs M F) ha hD (ht.mesh hgrid) W hn q h₂ h₃
    (fun k => (Z k).d) (fun k => (Z k).c) m ?_)
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have ht' : T ⊆ range L := fun k hk =>
      mem_range.mpr (show k+1 ≤ L from (hz k hk).2.1 ▸ (hz k hk).1.2.1)
    simp only [q,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ht']
    refine sum_le_sum fun k hk => ?_
    rw [← (hz k hk).2.1]
    exact (h₁ k hk).2
  intro k hk hk'
  have hm : k ∈ T := by by_contra hn';simp [q,hn'] at hk'
  obtain ⟨h,hw',hd,hr⟩ := hz k hm
  rw [← hw']
  have hc' : (Z k).c ≤ (Z k).w := h.2.2.2.1.trans (Nat.le_add_right _ _)
  exact ⟨h.2.2.1,high_plan M F ht (h.2.2.1.trans hc') h.2.1 hp hd,
    low_plan M F ht hc' h.2.1 hr⟩

end Barrier.Rows
