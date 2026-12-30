import Barrier.TripleData
import Barrier.Record
import Asymptotic.Marks
noncomputable section
namespace Barrier.Triples
open Finset ErdosAsymptotic.Grid Plant
open scoped Classical
variable {V I Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]

variable {U : Type} [Fintype U] [Nonempty U]
abbrev Draw (V U : Type) := (V → U) × (Fin 3 → V)
variable (q : Law V) (R : V → U → Prop)

def mass (x : Draw V U) :=
  bit (box R x.1) / (Fintype.card (V → U):ℝ) * (q.iid (Fin 3)).p x.2

theorem mass_nn (x : Draw V U) : 0 ≤ mass q R x :=
  mul_nonneg (div_nonneg (bit_nn _) (by positivity)) ((q.iid _).nn _)

theorem mass_wt (P : Draw V U → Prop) : wt (mass q R) P =
    E (fun x => bit (box R x) * (q.iid (Fin 3)).avg (fun a => bit (P (x,a)))) := by
  unfold wt mass E Law.avg
  rw [Fintype.sum_prod_type,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun x _ => by
    rw [mul_sum,sum_mul]
    exact sum_congr rfl fun y _ => by ring

theorem mass_fst (P : (V → U) → Prop) :
    wt (mass q R) (fun x => P x.1) = pr (fun x => box R x ∧ P x) := by
  rw [mass_wt]
  simp only [Law.const,pr,bit_and]

theorem mass_sum : ∑ x, mass q R x = pr (box R) := by
  simpa [wt,bit_pos True.intro] using mass_fst q R (fun _ => True)

theorem pick_eq (a : V) : q.avg (fun x => bit (x = a)) = q.p a := by
  simp [Law.avg,bit]

theorem mass_one (P : (V → U) → Prop) (l : Fin 3) (a : V) :
    wt (mass q R) (fun x => P x.1 ∧ x.2 l = a) =
      pr (fun x => box R x ∧ P x)*q.p a := by
  rw [mass_wt]
  have he := q.iid_one l (fun x => bit (x = a))
  rw [pick_eq] at he
  simp only [bit_and,Law.mul,he,pr,E]
  simp only [← mul_assoc,← sum_mul,div_mul_eq_mul_div]

theorem mass_two (P : (V → U) → Prop) {l k : Fin 3} (hl : l ≠ k) (a b : V) :
    wt (mass q R) (fun x => P x.1 ∧ x.2 l = a ∧ x.2 k = b) =
      pr (fun x => box R x ∧ P x)*q.p a*q.p b := by
  rw [mass_wt]
  have he := q.iid_two hl (fun x y => bit (x = a) * bit (y = b))
  simp only [Law.mul,pick_eq,Law.mul'] at he
  simp only [bit_and,Law.mul,he,pr,E]
  simp only [← mul_assoc,← sum_mul,div_mul_eq_mul_div]

end Barrier.Triples
