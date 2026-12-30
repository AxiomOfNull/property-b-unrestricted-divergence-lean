import Barrier.Redraw

noncomputable section
namespace Barrier
open Finset ErdosAsymptotic.Grid
variable {V U H X ι F T : Type*} [Fintype V] [DecidableEq V] [Fintype U] [Nonempty U]
  [Fintype ι] [Fintype F] [DecidableEq F] [Fintype T]

/-- Weighted output of a single experiment, on a grid of times and centers. -/
def integrated (w : F → ℝ) (g : T → ℝ) (D : F → T → (V → U) → Prop) :=
  ∑ t, g t * E (fun x => ∑ f, w f * bit (D f t x))

theorem push_charges (tests : ι → Test V U X) (center : ι → F)
    (w : F → ℝ) (g : T → ℝ) (D : F → T → (V → U) → Prop)
    (q : ι → T → ℝ) (a n : ℝ)
    (hq : ∀ i t, 0 ≤ q i t)
    (mass : ∀ i, pr (tests i).minimum ≤ ∑ t, q i t)
    (cap : ∀ f t, (∑ i ∈ univ.filter (fun i => center i = f), q i t) ≤ g t * w f)
    (send : ∀ i t, 0 < q i t → ∀ x, (tests i).success a n x → D (center i) t x) :
    ∑ i, pr (tests i).minimum * pr ((tests i).success a n) ≤ integrated w g D := by
  let S i := (tests i).success a n
  let J f := univ.filter (fun i => center i = f)
  have h1 (i : ι) :
      pr (tests i).minimum * pr (S i) ≤ ∑ t, q i t * pr (D (center i) t) := by
    refine (mul_le_mul_of_nonneg_right (mass i) (pr_nn _)).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun t _ => ?_
    rcases (hq i t).eq_or_lt with hh|hh
    · simp [← hh]
    · exact mul_le_mul_of_nonneg_left (pr_mono (send i t hh)) hh.le
  refine (sum_le_sum (fun i _ => h1 i)).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun t _ => ?_
  rw [E_sum univ (fun x f => w f * bit (D f t x))]
  simp_rw [exp_mul]
  rw [mul_sum]
  have regroup :
      ∑ i, q i t * pr (D (center i) t) =
      ∑ f, (∑ i ∈ J f, q i t) * pr (D f t) := by
    simp only [J,sum_mul,sum_filter]
    rw [sum_comm (s := (univ : Finset F))]
    simp
  rw [regroup]
  refine sum_le_sum fun f _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (cap f t) (pr_nn _)

/-- Finite form of the continuation and summation in (13). The selection
condition may depend arbitrarily on the full sample. No number of centers
or number of times multiplies the probability of B. -/
theorem common_grid (r : ℕ → V → U → H) (href : Nested (obs r))
    (tests : ι → Test V U X) (center : ι → F)
    (w : F → ℝ) (g : T → ℝ) (D : F → T → (V → U) → Prop)
    (q : ι → T → ℝ) (B P : (V → U) → Prop) {a n : ℝ}
    (hn : 0 < n) (ha : 0 < a)
    (valid : ∀ i, (tests i).Valid B n)
    (cover : ∀ x, P x → ∃ i, (tests i).minimum x ∧ (tests i).active r a n x)
    (hq : ∀ i t, 0 ≤ q i t)
    (mass : ∀ i, pr (tests i).minimum ≤ ∑ t, q i t)
    (cap : ∀ f t, (∑ i ∈ univ.filter (fun i => center i = f), q i t) ≤ g t * w f)
    (send : ∀ i t, 0 < q i t → ∀ x, (tests i).success a n x → D (center i) t x) :
    a^2/24 * (pr P - 2 * pr B / a) ≤ integrated w g D := by
  let Z x := ∃ j, High (obs r j) B (a/2) x
  have hz : pr Z ≤ 2 * pr B / a := by
    rw [le_div_iff₀ ha]
    have h : a/2 * pr Z ≤ pr B := maximal _ href B _ (by positivity)
    linarith only [h]
  let Q i x := (tests i).minimum x ∧ (tests i).active r a n x ∧ ¬ Z x
  have h₁ : pr P - 2 * pr B / a ≤ ∑ i, pr (Q i) := by
    have h : pr (fun x => P x ∧ Z x) ≤ pr Z := pr_mono fun _ hx => hx.2
    have hs := pr_split P Z
    have hu : pr (fun x => P x ∧ ¬Z x) ≤ ∑ i, pr (Q i) := by
      apply union_bound (I := univ) (Q := Q)
      rintro x ⟨hp,hz'⟩
      obtain ⟨i,hm,hact⟩ := cover x hp
      exact ⟨i, mem_univ _,hm,hact,hz'⟩
    linarith only [hz,hs,h,hu]
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ a^2/24)).trans ?_
  rw [mul_sum]
  refine le_trans ?_ (push_charges tests center w g D q a n hq mass cap send)
  refine sum_le_sum fun i _ => ?_
  exact (tests i).charge r B (Q i) hn ha (valid i) (fun _ h => h.1)
    (fun _ h => h.2.1) (fun _ h hbad => h.2.2 ⟨_,hbad⟩)

end Barrier
