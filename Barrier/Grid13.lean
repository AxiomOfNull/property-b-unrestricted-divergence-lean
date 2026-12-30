import Barrier.Offers

noncomputable section
namespace Barrier.Rows
open Finset ErdosAsymptotic.Grid

variable {V U R C T I : Type*} [DecidableEq V] [Fintype V] [Fintype U] [Nonempty U]
    [Fintype C] [DecidableEq C] [Fintype T] [DecidableEq T] [Fintype I]
    (M : System V U R)

/-- Center mass at a single, unplanted common prefix. -/
def value (a n : ℝ) (F : C → Finset V) (w : C → ℝ) (t : ℕ) (x : V → U) :=
  ∑ c, w c * bit (good M a n (F c) t x)

/-- Exact finite-grid version of the passage to (13). The index may code
a center, minimum and level. a is the lower activity fraction after removing
the protected labels, with a factor of four reserved for continuation.
The support checks, including all min tests, can be retrospective. -/
theorem grid13 (F : C → Finset V) (w : C → ℝ) (g : T → ℝ) (atTime : T → ℕ)
    (f : I → C) (s u : I → ℕ) (dest : I → T) (J : ℕ)
    (P : (V → U) → Prop) {a n : ℝ} (hn : 0 < n) (ha : 0 < a)
    (hw : ∀ c, 0 ≤ w c) (hg : ∀ t, 0 ≤ g t)
    (hsize : ∀ c, ((F c).card : ℝ) ≤ n)
    (hstep : ∀ i, u i ≤ atTime (dest i))
    (hlast : ∀ t, atTime t ≤ M.last)
    (hmarginal : ∀ i, ∀ v ∈ labels M (F (f i)),
      1/3 ≤ pr (fun x => arrived M (atTime (dest i)) x v))
    (hmin : ∀ i, pr (minAt M (F (f i)) (s i)) ≤ g (dest i) * w (f i))
    (mult : ∀ c t, (univ.filter (fun i => f i = c ∧ dest i = t)).card ≤ J)
    (cover : ∀ x, P x → ∃ i, minAt M (F (f i)) (s i) x ∧
        Rich M (F (f i)) (u i) (atTime (dest i)) a n x) :
    a^2/24 * (pr P - 2 * pr (bad M) / a) ≤
      ∑ t, (J:ℝ) * g t * E (value M a n F w (atTime t)) := by
  let tests i := trial M (F (f i)) (s i) (u i) (atTime (dest i))
  let q i t := if dest i = t then pr (minAt M (F (f i)) (s i)) else 0
  let D c t := good M a n (F c) (atTime t)
  refine common_grid (reveal M) (nested M) tests f w (fun t => J*g t) D q
    (bad M) P hn ha ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun i => valid M _ _ _ _ (hsize _) (hmarginal i)
  · intro x hx
    obtain ⟨i,h₁,h₂⟩ := cover x hx
    exact ⟨i,h₁,active_of_rich M _ (hstep i) h₂⟩
  · intro i t
    unfold q
    split
    · exact pr_nn _
    · exact le_rfl
  · intro i
    simp [q,tests,trial]
  · intro c t
    let S := univ.filter (fun i => f i = c ∧ dest i = t)
    have hh : (∑ i ∈ univ.filter (fun i => f i = c), q i t) =
        ∑ i ∈ S, pr (minAt M (F (f i)) (s i)) := by
      simp only [S,q,← sum_filter, filter_filter]
    rw [hh]
    refine le_trans (sum_le_card_nsmul _ _ (g t * w c) ?_) ?_
    · intro i hi
      obtain ⟨h₁,h₂⟩ := (mem_filter.mp hi).2
      simpa only [h₁,h₂] using hmin i
    · rw [nsmul_eq_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mult c t)) (mul_nonneg (hg t) (hw c))
  · intro i t hi
    have he : dest i = t := by
      by_contra h
      simp [q,h] at hi
    subst t
    exact persist M _ le_rfl (hlast _)

end Barrier.Rows
