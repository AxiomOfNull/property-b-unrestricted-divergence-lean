import Barrier.Box

/-! Factorization on a fixed box, without turning a random choice of slots
into conditioning data. -/
noncomputable section
namespace Barrier
open Finset ErdosAsymptotic.Grid
variable {V U ι : Type*} [Fintype V] [DecidableEq V] [Fintype U]

def joint (R : V → U → Prop) (P : (V → U) → Prop) :=
  pr (fun x => box R x ∧ P x)

theorem joint_nn (R : V → U → Prop) (P : (V → U) → Prop) : 0 ≤ joint R P :=
  pr_nn _

theorem joint_mono {R : V → U → Prop} {P Q : (V → U) → Prop}
    (h : ∀ x, box R x → P x → Q x) : joint R P ≤ joint R Q :=
  pr_mono fun x hx => ⟨hx.1,h x hx.1 hx.2⟩

theorem joint_le (R : V → U → Prop) (P : (V → U) → Prop) :
    joint R P ≤ pr (box R) := pr_mono fun _ h => h.1

/-- Independence *after* fixing all the separate coordinate restrictions. -/
theorem block_mul (R : V → U → Prop) {S : V → Prop} {P Q : (V → U) → Prop}
    (hp : Reads S P) (hq : Reads (fun v => ¬ S v) Q) :
    joint R (fun x => P x ∧ Q x) * pr (box R) = joint R P * joint R Q := by
  classical
  unfold joint
  rw [← pr_rect,← pr_rect]
  unfold pr E
  rw [← Equiv.sum_comp (switch S (U := U))]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  let z' := switch S z
  have ep := hp z'.1 z.1 (fun v h => by simp [z',switch,h])
  have eq := hq z'.1 z.2 (fun v h => by simp [z',switch,h])
  have eb : (box R z'.1 ∧ box R z'.2) ↔ (box R z.1 ∧ box R z.2) := by
    constructor
    · rintro ⟨a,b⟩
      constructor <;> intro v <;> specialize a v <;> specialize b v <;>
        by_cases h : S v <;> simp [z',switch,h] at a b <;> assumption
    · rintro ⟨a,b⟩
      constructor <;> intro v <;> by_cases h : S v <;> simp [z',switch,h] <;>
        first | exact a v | exact b v
  change bit ((box R z'.1 ∧ P z'.1 ∧ Q z'.1) ∧ box R z'.2) =
    bit ((box R z.1 ∧ P z.1) ∧ box R z.2 ∧ Q z.2)
  rw [ep,eq]
  apply congrArg bit
  exact propext ⟨fun h => let b := eb.mp ⟨h.1.1,h.2⟩
                          ⟨⟨b.1,h.1.2.1⟩,b.2,h.1.2.2⟩,
                 fun h => let b := eb.mpr ⟨h.1.1,h.2.1⟩
                          ⟨⟨b.1,h.1.2,h.2.2⟩,b.2⟩⟩

theorem block_step [DecidableEq ι] (R : V → U → Prop) {D : ι → Finset V}
    (hd : Pairwise (fun i j => Disjoint (D i) (D j)))
    {P : ι → (V → U) → Prop} (hp : ∀ i, Reads (fun v => v ∈ D i) (P i))
    (i : ι) (A : Finset ι) (hi : i ∉ A) :
    joint R (fun x => ∀ j ∈ insert i A, P j x) * pr (box R) =
      joint R (P i) * joint R (fun x => ∀ j ∈ A, P j x) := by
  classical
  simp only [forall_mem_insert]
  refine block_mul R (hp i) ?_
  intro x y h
  refine forall_congr' fun j => forall_congr' fun hj => hp j x y ?_
  exact fun v hv => h v (disjoint_left.mp (hd (show j ≠ i from
    fun hji => hi (hji ▸ hj))) hv)

theorem block_comparison (R : V → U → Prop) {D : ι → Finset V}
    (hd : Pairwise (fun i j => Disjoint (D i) (D j)))
    {P Q : ι → (V → U) → Prop}
    (hp : ∀ i, Reads (fun v => v ∈ D i) (P i))
    (hq : ∀ i, Reads (fun v => v ∈ D i) (Q i))
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i, joint R (P i) ≤ c i * joint R (Q i)) (A : Finset ι) :
    joint R (fun x => ∀ j ∈ A, P j x) ≤
      (∏ j ∈ A, c j) * joint R (fun x => ∀ j ∈ A, Q j x) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rcases (pr_nn (box R)).eq_or_lt with hz|hz
    · exact ((joint_le _ _).trans_eq hz.symm).trans
        (mul_nonneg (prod_nonneg fun j _ => hc j) (joint_nn _ _))
    apply le_of_mul_le_mul_right _ hz
    rw [block_step R hd hp i A hi,mul_assoc,block_step R hd hq i A hi,prod_insert hi]
    refine le_trans (mul_le_mul (h i) ih (joint_nn _ _) (mul_nonneg (hc i) (joint_nn _ _))) ?_
    exact le_of_eq (by ring)

end Barrier
