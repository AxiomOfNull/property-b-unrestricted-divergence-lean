import Barrier.Adaptive

/-! Weighted late comparison. Hall extraction is performed separately at
each outcome. An auxiliary coloring then separates the candidate sets with
probability bounded below on every successful outcome. In the other order
of averaging the colors are fixed before seeing the future. -/
noncomputable section
namespace Barrier
open Finset ErdosAsymptotic.Grid

theorem transpose {X Y : Type*} [Fintype X] [Fintype Y] (P : X → Y → Prop) :
    E (fun x => pr (P x)) = E (fun y => pr (fun x => P x y)) := by
  unfold pr E
  simp only [div_eq_mul_inv,← sum_mul]
  rw [sum_comm]
  ring

variable {V U ι : Type*} [Fintype V] [DecidableEq V] [Fintype U] [Nonempty U]
  [Fintype ι] [DecidableEq ι]

omit [Fintype U] [Nonempty U] in
theorem color_lower (Z : ι → Finset V) (L : ℕ → V → U → Prop)
    (mono : ∀ a b, a ≤ b → ∀ v u, L a v u → L b v u)
    (small : Fintype.card ι ≤ 4)
    (x : V → U) (hx : Adaptive Z L x) :
    1 ≤ 10^Fintype.card ι * pr (fun y : V → Option ι =>
      ∀ i, Burst (share (Z i) i y) (fun k => L (70*k)) x) := by
  obtain ⟨A,rep,hinj,hr,hs,ht⟩ := hx
  obtain ⟨D,hsub,hcard,hd⟩ := Four.extract small A rep hinj hr
  have hd' (i : ι) : (D i).Nonempty := by
    rw [← card_pos,hcard]
    exact lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _)
  refine (scatter small D hd hd').trans (mul_le_mul_of_nonneg_left (pr_mono ?_) (by positivity))
  intro y hy i
  have hh : (A i).card ≤ 70 * (share (D i) i y).card := by
    have h₁ := hy i
    have h₂ := hcard i
    unfold Four.quota at h₂
    omega
  refine ⟨share (D i) i y,filter_subset_filter _ ((hsub i).trans (hs i)),?_,?_⟩
  · apply card_pos.mp
    have h₁ := hy i
    have h₂ := card_pos.mpr (hd' i)
    omega
  · intro v hv
    exact mono _ _ hh _ _ (ht i v (hsub i (mem_filter.mp hv).1))

/-- Uniform conditional comparison for four slots, any subset of which can
be summed away at its marginal price. Point probabilities need not agree.
A zero-probability history is permitted. -/
theorem weighted_adaptive (R : V → U → Prop) (Z : ι → Finset V)
    (L : ℕ → V → U → Prop) (Y : V → U → Prop) (keep : ι → Prop) [DecidablePred keep]
    (mono : ∀ a b, a ≤ b → ∀ v u, L a v u → L b v u)
    (small : Fintype.card ι ≤ 4) (c : ℝ) (hc : 1 ≤ c)
    (cap : ∀ i (k : ℕ), 0 < k → ∀ v ∈ Z i, probAt R v (L (70*k) v) ≤ c*k*probAt R v (Y v)) :
    joint R (Adaptive Z L) ≤
      (120*c)^Fintype.card ι * (∏ i, KeptFee R Z Y keep i) * joint R (Quick Z Y keep) := by
  let W (x : V → U) (y : V → Option ι) := box R x ∧
    ∀ i, Burst (share (Z i) i y) (fun k => L (70*k)) x
  let B := (12*c)^Fintype.card ι * (∏ i, KeptFee R Z Y keep i) * joint R (Quick Z Y keep)
  have lower (x : V → U) :
      bit (box R x ∧ Adaptive Z L x) ≤ 10^Fintype.card ι * pr (W x) := by
    by_cases h : box R x ∧ Adaptive Z L x
    · rw [bit_pos h]
      refine (color_lower Z L mono small x h.2).trans
        (mul_le_mul_of_nonneg_left (pr_mono ?_) (by positivity))
      exact fun y hy => ⟨h.1,hy⟩
    · rw [bit_neg h]
      exact mul_nonneg (by positivity) (pr_nn _)
  have upper (y : V → Option ι) : pr (fun x => W x y) ≤ B := by
    let D i := share (Z i) i y
    have hd : Pairwise (fun i j => Disjoint (D i) (D j)) := by
      intro i j hij
      refine disjoint_left.mpr fun v hi hj => hij ?_
      exact Option.some.inj ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
    exact fixed_buckets R Z D hd (fun _ => filter_subset _ _) (fun k => L (70*k))
      Y keep c hc cap
  have hu := E_mono lower
  rw [exp_mul,transpose W] at hu
  have hh := E_mono upper
  rw [E_const] at hh
  refine hu.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_)
  unfold B
  rw [show 120*c = 10*(12*c) by ring, mul_pow (10:ℝ) (12*c)]
  simp only [mul_assoc,le_refl]

end Barrier
