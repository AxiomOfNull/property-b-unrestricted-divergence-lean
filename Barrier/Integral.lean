import Barrier.Pivots

noncomputable section
namespace Barrier.Plant
open Finset ErdosAsymptotic.Grid
variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [Nonempty U]
  {τ : V → U → ℕ} {r : V → ℝ} {L t : ℕ}

theorem delta (hm : Mesh τ r L) (ht : t < L) {f : Finset V → ℝ} (hf : Monotone f) :
    E (fun y => loss r f (mask τ (t+1) y)) ≤
    2 * (E (fun y => f (mask τ (t+1) y)) - E (fun y => f (mask τ t y))) := by
  have aux (W : (V → U) → ℝ) :
      ∑ s ∈ univ.image (mask τ (t+1)), E (fun y => W y * bit (mask τ (t+1) y = s)) = E W := by
    simpa [bit_pos True.intro] using pay_fibers (mask τ (t+1)) W (fun _ => True)
  rw [← E_sub,← aux,← aux (fun y => f (mask τ (t+1) y) - f (mask τ t y)),mul_sum]
  exact sum_le_sum fun s _ => pay hm ht s hf

theorem integrated (hm : Mesh τ r L) {f : Finset V → ℝ} (hf : Monotone f)
    (hu : ∀ s, 0 ≤ f s ∧ f s ≤ 1) :
    ∑ t ∈ range L, E (fun y => loss r f (mask τ (t+1) y)) ≤ 2 := by
  let g t := E (fun y => f (mask τ t y))
  refine le_trans (b := ∑ t ∈ range L, 2 * (g (t+1) - g t))
    (sum_le_sum fun t ht => delta hm (mem_range.mp ht) hf) ?_
  rw [← mul_sum,sum_range_sub]
  have h₁ : g L ≤ 1 := (E_mono (g:=fun _ => 1) (fun y => (hu _).2)).trans_eq (E_const _)
  have h₂ : 0 ≤ g 0 := E_nn fun y => (hu _).1
  linarith

theorem cross {S : V → Prop} {A : (V → U) → Prop} (ha : Reads S A)
    {g : (V → U) → ℝ} (hg : ∀ x y, (∀ v, ¬ S v → x v = y v) → g x = g y) :
    E (fun x => bit (A x) * g x) = pr A * E g := by
  classical
  have e (f k : (V → U) → ℝ) :
      E (fun z : (V → U) × (V → U) => f z.1 * k z.2) = E f * E k := by
    unfold E
    rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,div_mul_div_comm,sum_mul]
    simp_rw [mul_sum]
  have h := e (fun x => bit (A x) * g x) (fun _ => 1)
  rw [E_const,mul_one] at h
  rw [← h,pr,← e]
  unfold E
  rw [← Equiv.sum_comp (switch S (U:=U))]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [ha ((switch S z).1) z.1 (fun v h => by simp [switch,h]),
    hg ((switch S z).1) z.2 (fun v h => by simp [switch,h]),mul_one]

def pin (P : Finset V) (f : Finset V → ℝ) (S : Finset V) := f (S ∪ P)

theorem planted (τ : V → U → ℕ) (r : V → ℝ) (P : Finset V) (t : ℕ)
    (f : Finset V → ℝ) :
    E (fun x => bit (P ⊆ mask τ t x) * loss r (pin P f) (mask τ t x)) =
      pr (fun x => P ⊆ mask τ t x) * E (fun x => loss r (pin P f) (mask τ t x)) := by
  apply cross (S:=fun v => v ∈ P)
  · intro x y h
    constructor
    · intro hx v hv
      simpa [mask,h v hv] using hx hv
    · intro hy v hv
      simpa [mask,h v hv] using hy hv
  intro x y h
  have he (v) (hv : v ∉ P) : v ∈ mask τ t x ↔ v ∈ mask τ t y := by simp [mask,h v hv]
  have h₁ : mask τ t x ∪ P = mask τ t y ∪ P := by
    ext v
    by_cases hv : v ∈ P
    · simp [hv]
    · simp [hv,he v hv]
  refine sum_congr rfl fun v _ => ?_
  have h₂ : (mask τ t x).erase v ∪ P = (mask τ t y).erase v ∪ P := by
    ext w
    by_cases hw : w ∈ P
    · simp [hw]
    · simp [hw,he w hw]
  simp only [pin,h₁,h₂]

end Barrier.Plant
