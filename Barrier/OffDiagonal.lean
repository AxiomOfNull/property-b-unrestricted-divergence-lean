import Barrier.Matrix

noncomputable section
namespace Barrier.Matrix
open Finset

variable {A V X : Type*} [Fintype A] [Fintype V] [Fintype X]
    (μ : Law X) (p : Channel X A) (q : Channel X V) (f : A → V → V → V → ℝ) {k : ℕ}

structure Trim (ν : Law V) (L R : ℝ) : Prop where
  nn : ∀ a b c v, 0 ≤ f a b c v
  high : ∀ a b c v, L * f a b c v ≤ f a b c v ^ 2
  first : ∀ a c v, ν.avg (fun b => f a b c v ^ 2) ≤ R
  second : ∀ a b v, ν.avg (fun c => f a b c v ^ 2) ≤ R
  last : ∀ a b c, ν.avg (fun v => f a b c v ^ 2) ≤ R

variable {L R : ℝ} (h : Trim f q.base L R) (hL : 0 < L) (hR : 0 ≤ R)
include h hL hR in
theorem common_sq {i j : Idx k} (h₁ : i.1 = j.1) (h₂ : i.2 ≠ j.2) :
    cost μ (record p q k) q.base (predict f i) (predict f j) ^ 2 ≤
      (μ.pair μ).avg (fun z => p.energy z * q.energy z^3) * (R*(R/L)^2) := by
  have hs : Sliced q.base q.base (fun z : A × V => f z.1 z.2) L R :=
    ⟨fun _ => h.nn _ _,fun _ => h.high _ _,fun _ => h.last _ _,fun _ => h.second _ _⟩
  have hh := hs.mixed μ (p.tensor q) q hL hR
  simp only [Channel.tensor_energy,Channel.tensor_sample,Law.pair_avg,mul_assoc,← pow_succ'] at hh
  simp only [cost,record,Law.pair_avg,predict]
  change (μ.avg (fun x => twice q (p.sample x) (q.sample x) f i j))^2 ≤ _
  simp_rw [common q f _ _ h₁ h₂]
  exact hh

include h hL hR in
theorem separate_sq {i j : Idx k} (h₁ : i.1 ≠ j.1) (h₂ : i.2 ≠ j.2) :
    cost μ (record p q k) q.base (predict f i) (predict f j) ^ 2 ≤
      (μ.pair μ).avg (fun z => p.energy z * q.energy z^4) * (R*(R/L)^2) := by
  have hs : Sliced (q.tensor q).base q.base (fun a z => f a z.1 z.2) L R := by
    refine ⟨fun _ _ => h.nn _ _ _,fun _ _ => h.high _ _ _,fun _ _ => h.last _ _ _,?_⟩
    intro a v
    change (q.base.pair q.base).avg _ ≤ _
    rw [Law.pair_avg]
    exact (q.base.mono (fun b => h.second a b v)).trans_eq (q.base.const _)
  have hh := hs.mixed μ p (q.tensor q) hL hR
  simp only [Channel.tensor_energy,Channel.tensor_sample,← sq,← pow_mul] at hh
  simp only [cost,record,Law.pair_avg,predict]
  change (μ.avg (fun x => twice q (p.sample x) (q.sample x) f i j))^2 ≤ _
  simp_rw [separate q f _ _ h₁ h₂]
  norm_num only [Law.pair_avg] at hh ⊢
  exact hh

include h hL hR in
theorem mixed {i j : Idx k} (hne : i ≠ j) {U B : ℝ} (hB : 0 ≤ B)
    (h₃ : (μ.pair μ).avg (fun z => p.energy z * q.energy z^3) ≤ U)
    (h₄ : (μ.pair μ).avg (fun z => p.energy z * q.energy z^4) ≤ U)
    (hL' : U * (R*(R/L)^2) ≤ B^2) :
    cost μ (record p q k) q.base (predict f i) (predict f j) ≤ B := by
  apply le_of_sq_le_sq _ hB
  refine le_trans ?_ hL'
  by_cases h₁ : i.1 = j.1
  · have hh : i.2 ≠ j.2 := fun he => hne (Prod.ext h₁ he)
    exact (common_sq μ p q f h hL hR h₁ hh).trans (mul_le_mul_of_nonneg_right h₃ (by positivity))
  by_cases h₂ : i.2 = j.2
  · let g := fun a b c => f a c b
    have hg : Trim g q.base L R := ⟨fun _ _ _ => h.nn _ _ _,fun _ _ _ => h.high _ _ _,
      h.second,h.first,fun _ _ _ => h.last _ _ _⟩
    have eq : cost μ (record p q k) q.base (predict f i) (predict f j) =
        cost μ (record p q k) q.base (predict g i.swap) (predict g j.swap) := by
      unfold cost
      congr 1
      funext x
      simp only [record,Law.pair_avg,predict]
      exact swap q f (p.sample x) (q.sample x) i j
    rw [eq]
    exact (common_sq μ p q g hg hL hR (i := i.swap) (j := j.swap) h₂ h₁).trans
      (mul_le_mul_of_nonneg_right h₃ (by positivity))
  exact (separate_sq μ p q f h hL hR h₁ h₂).trans (mul_le_mul_of_nonneg_right h₄ (by positivity))

end Barrier.Matrix
