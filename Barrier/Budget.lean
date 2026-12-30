import Barrier.Slice

noncomputable section
namespace Barrier
open Finset

variable {X V T I : Type*} [Fintype X] [Fintype V] [Fintype T]
    (μ : Law X) (q : Channel X V) (K : X → Law T)

def corr (f : T → V → ℝ) :=
  μ.avg (fun x => (K x).avg (fun t => gram q.base (f t) (q.g x)))
def cost (ν : Law V) (f g : T → V → ℝ) :=
  μ.avg (fun x => (K x).avg (fun t => gram ν (f t) (g t)))

theorem corr_cost (f : T → V → ℝ) :
    corr μ q K f ^ 2 ≤ cost μ K q.base f f * (μ.sync K).avg (fun z => q.energy z.2) := by
  let p t v := (μ.post K t).avg (fun x => q.g x v)
  have hc : corr μ q K f = (μ.marginal K).avg (fun t => gram q.base (f t) (p t)) := by
    rw [corr,← μ.resample K (fun t x => gram q.base (f t) (q.g x))]
    unfold gram
    simp_rw [Law.commute (μ.post K _) q.base (fun x v => f _ v * q.g x v),Law.mul]
    rfl
  have he : (μ.sync K).avg (fun z => q.energy z.2) =
      (μ.marginal K).avg (fun t => gram q.base (p t) (p t)) := by
    simp only [Law.sync,Law.joint_avg,← Channel.density_sq,gram,p,Channel.density,sq]
  rw [hc,he,cost,← Law.marginal_avg μ K (fun t => gram q.base (f t) (f t))]
  apply Law.cs
  · exact fun _ => Law.nonneg _ fun _ => mul_self_nonneg _
  · exact fun _ => Law.nonneg _ fun _ => mul_self_nonneg _
  intro t
  unfold gram
  exact q.base.cs _ _ _ (fun _ => mul_self_nonneg _) (fun _ => mul_self_nonneg _)
    (fun _ => by ring_nf; exact le_rfl)

variable [Fintype I] [DecidableEq I]

theorem many_cost (f : I → T → V → ℝ) {c R B L : ℝ} (hc : 0 ≤ c)
    (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hu : (μ.sync K).avg (fun z => q.energy z.2) ≤ L)
    (h₁ : ∀ i, c ≤ corr μ q K (f i))
    (h₂ : ∀ i, cost μ K q.base (f i) (f i) ≤ R)
    (h₃ : ∀ i j, i ≠ j → cost μ K q.base (f i) (f j) ≤ B) :
    ((Fintype.card I:ℝ)*c)^2 ≤
      (Fintype.card I:ℝ)*(R+(Fintype.card I:ℝ)*B) * L := by
  let F t v := ∑ i, f i t v
  have he : corr μ q K F = ∑ i, corr μ q K (f i) := by
    unfold corr gram F
    simp only [sum_mul,Law.sum]
  have hl : (Fintype.card I:ℝ)*c ≤ corr μ q K F := by
    rw [he]
    simpa using sum_le_sum (s := univ) (fun i _ => h₁ i)
  refine (pow_le_pow_left₀ (by positivity) hl 2).trans ((corr_cost μ q K F).trans
    (mul_le_mul ?_ hu (Law.nonneg _ fun _ => q.en_nn _) (by positivity)))
  have he' : cost μ K q.base F F = ∑ i, ∑ j, cost μ K q.base (f i) (f j) := by
    unfold cost gram F
    simp only [sum_mul,mul_sum,Law.sum]
    rw [sum_comm]
  rw [he']
  have aux (i) : (∑ j, cost μ K q.base (f i) (f j)) ≤ R+(Fintype.card I:ℝ)*B := by
    refine (sum_le_sum (g := fun j => (if j=i then R else 0) + B) ?_).trans ?_
    · intro j _
      by_cases h : j = i
      · subst j; simpa using (h₂ i).trans (le_add_of_nonneg_right hB)
      · simpa [h] using h₃ i j (Ne.symm h)
    · simp [sum_add_distrib]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ) (fun i _ => aux i)

end Barrier
