import Barrier.Exterior

/-! Selection with arbitrary knowledge of the full experiment. The conditional
first moment is tested on an exterior history prior to the selection. -/
noncomputable section
namespace Barrier
open Finset ErdosAsymptotic.Grid

variable {Ω X : Type*} [Fintype Ω]

theorem exp_add (f g : Ω → ℝ) : E (fun x => f x + g x) = E f + E g := by
  unfold E
  rw [sum_add_distrib,add_div]

theorem exp_mul (c : ℝ) (f : Ω → ℝ) : E (fun x => c * f x) = c * E f := by
  unfold E
  rw [← mul_sum,mul_div_assoc]

def count (L : Finset X) (A : X → Ω → Prop) (x : Ω) : ℝ :=
  ∑ v ∈ L, bit (A v x)

omit [Fintype Ω] in
theorem count_le (L : Finset X) (A : X → Ω → Prop) (x : Ω) :
    count L A x ≤ (L.card : ℝ) := by
  refine (sum_le_sum (g := fun _ => (1:ℝ)) (fun v _ => ?_)).trans (by simp)
  unfold bit; split <;> norm_num

omit [Fintype Ω] in
theorem count_mono (L : Finset X) {A B : X → Ω → Prop} (x : Ω)
    (h : ∀ v ∈ L, A v x → B v x) : count L A x ≤ count L B x := by
  refine sum_le_sum fun v hv => ?_
  by_cases ha : A v x
  · rw [bit_pos ha,bit_pos (h v hv ha)]
  · rw [bit_neg ha]
    exact bit_nn _

theorem count_avg (L : Finset X) (A : X → Ω → Prop) (R : Ω → Prop) :
    E (fun x => bit (R x) * count L A x) = ∑ v ∈ L, pr (fun x => R x ∧ A v x) := by
  have h (x) : bit (R x) * count L A x = ∑ v ∈ L, bit (R x ∧ A v x) := by
    rw [count,mul_sum]
    refine sum_congr rfl fun v _ => ?_
    by_cases hr : R x
    · rw [bit_pos hr,one_mul,show (R x ∧ A v x) = A v x from propext (and_iff_right hr)]
    · rw [bit_neg hr,zero_mul,bit_neg (fun h : R x ∧ A v x => hr h.1)]
  simp_rw [h]
  exact E_sum _ _

theorem count_lower (L : Finset X) (A : X → Ω → Prop) (R : Ω → Prop) (b : ℝ)
    (h : ∀ x, R x → b ≤ count L A x) :
    b * pr R ≤ ∑ v ∈ L, pr (fun x => R x ∧ A v x) := by
  rw [← count_avg, pr, ← exp_mul]
  refine E_mono fun x => ?_
  by_cases hr : R x
  · simpa [bit_pos hr] using h x hr
  · simp [bit_neg hr]

/-- No independence across labels. The lower bound is normalized to n. -/
theorem count_tail (L : Finset X) (A : X → Ω → Prop) (R : Ω → Prop)
    {n b c : ℝ} (hn : 0 < n) (hcard : (L.card : ℝ) ≤ n) (hb : 0 ≤ b)
    (h : (b + c*n) * pr R ≤ ∑ v ∈ L, pr (fun x => R x ∧ A v x)) :
    c * pr R ≤ pr (fun x => R x ∧ b ≤ count L A x) := by
  have hu : (∑ v ∈ L, pr (fun x => R x ∧ A v x)) ≤
      b * pr R + n * pr (fun x => R x ∧ b ≤ count L A x) := by
    rw [← count_avg, pr, pr, ← exp_mul, ← exp_mul, ← exp_add]
    refine E_mono fun x => ?_
    by_cases hr : R x
    · by_cases hh : b ≤ count L A x
      · simp only [bit_pos hr,bit_pos (And.intro hr hh),one_mul,mul_one]
        exact ((count_le L A x).trans hcard).trans (le_add_of_nonneg_left hb)
      · simpa [bit,hr,hh] using (not_le.mp hh).le
    · simp [bit,hr]
  apply le_of_mul_le_mul_left _ hn
  linarith only [h.trans hu]

variable {V U H : Type*} [Fintype V] [DecidableEq V] [Fintype U] [Nonempty U]

/-- Existential projection. Even an adversarial event depending on all ranks
is replaced by a union of exterior cells. -/
def project (key : Ω → H) (P : Ω → Prop) (y : Ω) :=
  ∃ x, P x ∧ key y = key x

omit [Fintype V] [DecidableEq V] [Fintype U] [Nonempty U] in
theorem projected_reads (S : V → Prop) (r : ℕ → V → U → H) (i : ℕ)
    (P : (V → U) → Prop) : Reads S (project (part S r i) P) := by
  intro y z hy
  exact exists_congr fun x => and_congr_right fun _ => part_reads S r i x y z hy

theorem continue_projection (S : V → Prop) (r : ℕ → V → U → H) (i : ℕ)
    (B D P : (V → U) → Prop) (L : Finset X) (A : X → (V → U) → Prop)
    {n a : ℝ} (hn : 0 < n) (hcard : (L.card : ℝ) ≤ n) (ha : 0 < a)
    (hD : Reads S D) (hsub : ∀ y, D y → B y)
    (hsafe : ∀ x, P x → ¬ High (obs r i) B (a/2) x)
    (hactive : ∀ x, P x →
      2*a*n * pr (fun y => part S r i y = part S r i x) ≤
        ∑ v ∈ L, pr (fun y => part S r i y = part S r i x ∧ A v y)) :
    a/2 * pr (project (part S r i) P) ≤
      pr (fun y => a*n ≤ count L A y ∧ ¬ D y) := by
  let k := part S r i
  let G y := a*n ≤ count L A y
  refine (by_fiber k (project k P) (fun y => G y ∧ ¬D y) (a/2) 1 zero_le_one ?_).trans
    (one_mul _).le
  rintro z ⟨x,hx,hzx⟩
  change k z = k x at hzx
  rw [hzx,one_mul]
  let R y := k y = k x
  have hbad : pr (fun y => R y ∧ D y) ≤ a/2 * pr R :=
    le_of_not_gt fun h => hsafe x hx (high_lift S r i x B D hD hsub _ h)
  have hmany : a * pr R ≤ pr (fun y => R y ∧ G y) := by
    apply count_tail L A R hn hcard (mul_nonneg ha.le hn.le)
    rw [show a*n+a*n=2*a*n by ring]
    exact hactive x hx
  have hh := pr_split (fun y => R y ∧ G y) D
  have h1 : pr (fun y => (R y ∧ G y) ∧ D y) ≤ pr (fun y => R y ∧ D y) :=
    pr_mono fun _ h => ⟨h.1.1,h.2⟩
  have h2 : pr (fun y => (R y ∧ G y) ∧ ¬D y) ≤ pr (fun y => R y ∧ G y ∧ ¬D y) :=
    pr_mono fun _ h => ⟨h.1.1,h.1.2,h.2⟩
  refine (mul_le_mul_of_nonneg_left (pr_mono (fun y h => h.1 : ∀ y, k y = k x ∧
    project k P y → R y)) (by positivity : 0 ≤ a/2)).trans ?_
  change a/2 * pr R ≤ pr (fun y => R y ∧ G y ∧ ¬D y)
  linarith only [hh,h1,h2,hmany,hbad]

end Barrier
