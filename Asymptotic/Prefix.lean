module
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Bernoulli prefix masks. The sample space is finite and contains no time variables. -/
noncomputable section
namespace ErdosAsymptotic.Prefix
open Finset
variable {α ι : Type*} [DecidableEq α]

def weight (p : ℝ) (V S : Finset α) : ℝ :=
  p ^ S.card * (1-p) ^ (V.card-S.card)

def avg (p : ℝ) (V : Finset α) (F : Finset α → ℝ) : ℝ :=
  ∑ S ∈ V.powerset, weight p V S * F S

omit [DecidableEq α] in
@[simp] theorem avg_empty (p : ℝ) (F : Finset α → ℝ) : avg p ∅ F = F ∅ := by
  simp [avg, weight]

theorem avg_insert (p : ℝ) (V : Finset α) (F : Finset α → ℝ) {x : α}
    (hx : x ∉ V) :
    avg p (insert x V) F = (1-p)*avg p V F + p*avg p V (fun S => F (insert x S)) := by
  unfold avg
  rw [sum_powerset_insert hx, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun S hS => ?_
    have hle := card_le_card (mem_powerset.mp hS)
    have e : V.card + 1 - S.card = V.card - S.card + 1 := by omega
    rw [weight, weight, card_insert_of_notMem hx, e, pow_succ]
    ring
  · refine sum_congr rfl fun S hS => ?_
    have hn : x ∉ S := fun h => hx (mem_powerset.mp hS h)
    rw [weight, weight, card_insert_of_notMem hx, card_insert_of_notMem hn,
      Nat.add_sub_add_right, pow_succ]
    ring

@[simp] theorem avg_const (p : ℝ) (V : Finset α) (a : ℝ) :
    avg p V (fun _ => a) = a := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert x V hx ih => rw [avg_insert _ _ _ hx, ih]; ring

omit [DecidableEq α] in
theorem avg_linear (p a b : ℝ) (V : Finset α) (F G : Finset α → ℝ) :
    avg p V (fun S => a * F S + b * G S) = a * avg p V F + b * avg p V G := by
  unfold avg
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

omit [DecidableEq α] in
theorem avg_mono {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {V : Finset α} {F G : Finset α → ℝ} (h : ∀ S ⊆ V, F S ≤ G S) :
    avg p V F ≤ avg p V G := by
  refine sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (h S (mem_powerset.mp hS)) ?_
  exact mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)

omit [DecidableEq α] in
theorem avg_sum (p : ℝ) (V : Finset α) (I : Finset ι) (F : ι → Finset α → ℝ) :
    avg p V (fun S => ∑ i ∈ I, F i S) = ∑ i ∈ I, avg p V (F i) := by
  unfold avg
  simp_rw [mul_sum]
  rw [sum_comm]

/-- Thinning a prefix independently is a prefix at the product parameter. -/
theorem thin (p r : ℝ) (V : Finset α) (F : Finset α → ℝ) :
    avg p V (fun S => avg r S F) = avg (p*r) V F := by
  induction V using Finset.induction_on generalizing F with
  | empty => simp
  | @insert x V hx ih =>
    rw [avg_insert _ _ _ hx, avg_insert _ _ _ hx]
    have key : avg p V (fun S => avg r (insert x S) F) =
        (1-r)*avg p V (fun S => avg r S F) +
        r*avg p V (fun S => avg r S (fun A => F (insert x A))) := by
      rw [← avg_linear]
      refine sum_congr rfl fun S hS => ?_
      dsimp
      rw [avg_insert r S F (fun h => hx (mem_powerset.mp hS h))]
    rw [key, ih, ih]
    ring

/-- Unnormalized disintegration. No assertion about a best or first selected tail. -/
theorem force (p : ℝ) (V T : Finset α) (h : T ⊆ V) (F : Finset α → ℝ) :
    avg p V (fun S => if T ⊆ S then F S else 0) =
      p ^ T.card * avg p (V \ T) (fun R => F (R ∪ T)) := by
  induction T using Finset.induction_on generalizing V F with
  | empty => simp
  | @insert x T hx ih =>
    have hv : x ∈ V := h (mem_insert_self _ _)
    have ht : T ⊆ V.erase x := by
      intro a ha
      exact mem_erase.mpr ⟨fun e => hx (e ▸ ha), h (mem_insert_of_mem ha)⟩
    have e : V \ insert x T = V.erase x \ T := by
      ext a
      simp only [mem_sdiff, mem_insert, mem_erase]
      tauto
    have ez : avg p (V.erase x) (fun S => if insert x T ⊆ S then F S else 0) = 0 := by
      refine (show _ = avg p (V.erase x) (fun _ => 0) from ?_).trans (avg_const _ _ _)
      refine sum_congr rfl fun S hS => ?_
      have hn : ¬ insert x T ⊆ S :=
        fun hc => notMem_erase x V (mem_powerset.mp hS (hc (mem_insert_self _ _)))
      simp [hn]
    have ei : (fun S => if insert x T ⊆ insert x S then F (insert x S) else (0 : ℝ)) =
        (fun S => if T ⊆ S then F (insert x S) else 0) := by
      funext S
      have hi : insert x T ⊆ insert x S ↔ T ⊆ S := by
        constructor
        · intro hs y hy
          exact (mem_insert.mp (hs (mem_insert_of_mem hy))).resolve_left (fun hxy => hx (hxy ▸ hy))
        · exact fun hs => insert_subset_insert x hs
      simp only [hi]
    conv_lhs => rw [← insert_erase hv, avg_insert _ _ _ (notMem_erase x V)]
    rw [ez, ei, ih _ ht (fun R => F (insert x R)), e, card_insert_of_notMem hx, pow_succ]
    simp only [union_insert]
    ring

/-- The size-biased law, allowing joint tests depending on the chosen index.
The nested sums preserve repeated indices even when their sets coincide. -/
theorem plant_joint (p : ℝ) (V : Finset α) (I : Finset ι) (U : ι → Finset α)
    (hU : ∀ i ∈ I, U i ⊆ V) (F : ι → Finset α → ℝ) :
    avg p V (fun S => ∑ i ∈ I, if U i ⊆ S then F i S else 0) =
      ∑ i ∈ I, p ^ (U i).card * avg p (V \ U i) (fun R => F i (R ∪ U i)) := by
  rw [avg_sum p V I (fun i S => if U i ⊆ S then F i S else 0)]
  exact sum_congr rfl (fun i hi => force p V (U i) (hU i hi) (F i))

end ErdosAsymptotic.Prefix
