import Barrier.Experiment

noncomputable section
namespace Barrier.Rows
open Finset ErdosAsymptotic.Grid Plant Real Series
variable {V R C : Type} [Fintype V] [DecidableEq V] [Fintype C] [Fintype R] {D L : ℕ} [NeZero D]
    (M : System V (Fin D) R) (b r : V → ℕ) (F : C → Finset V)
    (μ : Law C) (w : R → ℝ) (q : ℕ → ℝ)

structure RegularGrid (L : ℕ) (a K α n η X H A₁ A₂ : ℝ) : Prop where
  clock : Window M b r 0 L
  fine : 6 * (∑ v, (r v:ℝ)) ≤ D
  last : L ≤ M.last
  nonneg : ∀ t < L, 0 ≤ q t
  prior : ∀ i ∈ M.rows, 0 ≤ w i
  total : ∑ i ∈ M.rows, w i ≤ K
  rowSize : ∀ i, ((M.edge i).card:ℝ) ≤ n
  variation : ∀ i j, (∑ v ∈ M.edge i, (r v:ℝ)) ≤ (∑ v ∈ M.edge j, (r v:ℝ)) + n/H
  tilt : ∀ i ∈ M.rows, ∀ t < L,
    q t * ((1/2:ℝ)^(M.edge i).card * exp (∑ v ∈ M.edge i, delta M (t+1) v)) * D ≤ n^2*w i/6
  rowEnergy : Plant.Frame.Chosen.energy M.rows w (projection M) a ≤ K
  centerEnergy : SelfBound μ (centers M F) a K
  centerSize : ∀ c, ((F c).card:ℝ) ≤ n
  point : ∀ v, ∑ i ∈ M.rows, w i * bit (v ∈ projection M i) ≤ K*X/n
  centerPoint : ∀ v, prob μ (fun c => v ∈ centers M F c) ≤ A₁/n
  centerPair : ∀ v v', v ≠ v' →
    prob μ (fun c => v ∈ centers M F c ∧ v' ∈ centers M F c) ≤ A₂/n^2
  shared : (∑ i ∈ M.rows, w i * prob μ (fun c => overlap M F c i)) ≤ K*η
  limit : (M.limit:ℝ) ≤ η*(α*n)

variable {M b r F μ w q} {a K α n η X H A₁ A₂ : ℝ}

namespace RegularGrid
theorem valid (h : RegularGrid M b r F μ w q L a K α n η X H A₁ A₂) :
    (frame M r F μ w q L α n).Valid a K α n := by
  have hd : 0 < (D:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hr (v) : 1 ≤ (r v:ℝ) := by exact_mod_cast (show 1 ≤ r v from h.clock.speed v)
  refine ⟨hr,fun y => div_nonneg (h.nonneg _ y.1.isLt) (by positivity),h.prior,h.total,
    fun i _ => h.rowSize i,?_,h.centerEnergy,fun y c => realize M F α n _ _ c⟩
  refine gridPaid _ _ _ hd (fun v => zero_le_one.trans (hr v)) h.prior
    (h.clock.mesh h.fine) ?_
  intro i hi t ht
  refine le_trans ?_ (h.tilt i hi t ht)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (h.nonneg _ ht)) hd.le
  have eq : (fun x => M.edge i ⊆ mask M.time (t+1) x) =
      (fun x => ∀ v ∈ M.edge i, M.time v (x v) ≤ t+1) := by
    ext x; simp [mask,subset_iff]
  dsimp only [frame]
  rw [eq,all_pr _ (fun v z => M.time v z ≤ t+1)]
  exact envelope _ _ _ (fun v _ => by unfold delta; linarith)

theorem sampled (h : RegularGrid M b r F μ w q L a K α n η X H A₁ A₂) (hn : 0 < n) :
    Array.Admissible μ (centers M F) n a K A₁ A₂ :=
  Array.from_pairs _ _ hn (fun c => (Nat.cast_le.mpr (card_le_card
    (show centers M F c ⊆ F c from inter_subset_left))).trans (h.centerSize c))
    h.centerEnergy h.centerPoint h.centerPair

theorem projected (h : RegularGrid M b r F μ w q L a K α n η X H A₁ A₂) :
    (frame M r F μ w q L α n).Projected (projection M) (overlap M F) a K α n η X H := by
  refine ⟨?_,fun i => (Nat.cast_le.mpr (card_le_card (show projection M i ⊆ M.edge i
    from inter_subset_left))).trans (h.rowSize i),?_,h.variation,h.rowEnergy,h.point,h.shared,?_⟩
  · intro i c
    ext v
    simp [frame,projection,centers]
  · intro i j v hv
    obtain ⟨hv₁,hv₂⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨(mem_inter.mp hv₁).1,fun hx => hv₂ (mem_inter.mpr ⟨hx,(mem_inter.mp hv₁).2⟩)⟩
  · intro y c hc
    exact few_misses M F _ _ c ((Nat.cast_le.mpr hc.2).trans h.limit)

end RegularGrid
end Barrier.Rows
