import Barrier.SlotPattern

noncomputable section
namespace Barrier.Rows
open Finset ErdosAsymptotic.Grid
open scoped Classical
variable {V R ι : Type} [Fintype V] [DecidableEq V] {D : ℕ} [NeZero D]
    (M : System V (Fin D) R) (F : Finset V)

variable [Fintype ι] (u g : ℕ) (a : ι → V) (K : ι → Prop) [DecidablePred K]

def levy (x : V → Fin D) := ∏ i, if K i then 1 else fee M F u (u+g) x (a i)

theorem levy_nn (x : V → Fin D) : 0 ≤ levy M F u g a K x := by
  refine prod_nonneg fun i _ => ?_
  split
  · exact zero_le_one
  exact fee_nn _ _ _ _ _ _

theorem levy_predictable {x y : V → Fin D} (hy : box (fiber M F u x) y) :
    levy M F u g a K y = levy M F u g a K x := by
  simp only [levy,fee_predictable M hy]

variable {M F u g a} {d : ℕ} {h : ι → ℕ}
theorem Pattern.cost {T : ι → Prop} [DecidablePred T] {x : V → Fin D} (hh : ∀ i, h i ≤ u)
    (hp : Pattern M F d u g h a T x) :
    (∏ i : Subtype T, KeptFee (fiber M F u x) (menus M F u h a T x)
      (fun v z => M.time v z ≤ u+g) (fun j => K j.val) i) ≤ levy M F u g a K x := by
  classical
  let p (i : ι) := if K i then (1:ℝ) else fee M F u (u+g) x (a i)
  have he (i : ι) (hi : ¬T i) : p i = 1 := by
    obtain ⟨v,_,ht,hl⟩ := hp
    have he := paid_early M F x (u+g) (ht i).1 (le_of_not_gt (mt (hl i).mpr hi))
    simp [p,he]
  have heq : levy M F u g a K x = ∏ i : Subtype T, p i.val := by
    change (∏ i, p i) = _
    rw [← Fintype.prod_subtype_mul_prod_subtype T p,
      prod_eq_one (f:=fun i : {i // ¬T i} => p i.val) (fun i _ => he i.val i.property),mul_one]
  rw [heq]
  apply prod_le_prod₀
  · intro i _
    unfold KeptFee price
    split
    · exact zero_le_one
    exact le_min zero_le_one (sum_nonneg fun _ _ => (prob_bounds _ _ _).1)
  intro i _
  by_cases ht : K i.val
  · simp [KeptFee,ht,p]
  simp only [p,KeptFee,ite_eq_right ht]
  exact option_fee M F _ _ (hh _) _

end Barrier.Rows
