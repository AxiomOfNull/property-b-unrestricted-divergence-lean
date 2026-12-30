module
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
For a fixed plant the time derivative acts only on nonplant coordinates.
The indices are arbitrary and the tail function need not be injective.
-/
noncomputable section
open Finset
namespace ErdosAsymptotic.Distance

variable {α ι : Type*} [DecidableEq α]

def dist (T U : Finset α) : ℝ := ((U \ T).card : ℝ)

def mass (I : Finset ι) (U : ι → Finset α) (T S : Finset α) : ℝ :=
  ∑ a ∈ I, if U a ⊆ S then dist T (U a) else 0

def count (I : Finset ι) (U : ι → Finset α) (S : Finset α) : ℝ :=
  ((I.filter (fun a => U a ⊆ S)).card : ℝ)

theorem dist_nonneg (T U : Finset α) : 0 ≤ dist T U := by
  unfold dist
  positivity

theorem mass_nonneg (I : Finset ι) (U : ι → Finset α) (T S : Finset α) :
    0 ≤ mass I U T S := by
  refine sum_nonneg fun a _ => ?_
  split
  · exact dist_nonneg _ _
  · exact le_rfl

theorem mass_mono (I : Finset ι) (U : ι → Finset α) (T : Finset α) :
    Monotone (mass I U T) := by
  intro S R h
  refine sum_le_sum fun i _ => ?_
  by_cases hi : U i ⊆ S
  · simp [hi, Finset.Subset.trans hi h]
  · simp only [ite_eq_right hi]
    split
    · exact dist_nonneg _ _
    · exact le_rfl

theorem erase_loss (I : Finset ι) (U : ι → Finset α) (T S : Finset α) (x : α) :
    mass I U T S - mass I U T (S.erase x) =
      ∑ a ∈ I, if U a ⊆ S then (if x ∈ U a then dist T (U a) else 0) else 0 := by
  unfold mass
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he : U i ⊆ S.erase x ↔ U i ⊆ S ∧ x ∉ U i := by
    constructor
    · intro h
      exact ⟨h.trans (erase_subset _ _), fun hx => notMem_erase _ _ (h hx)⟩
    · rintro ⟨h, hn⟩ y hy
      exact mem_erase.mpr ⟨fun e => hn (e ▸ hy), h hy⟩
  by_cases hu : U i ⊆ S <;> by_cases hx : x ∈ U i <;> simp [he, hu, hx]

/-- Exact second moment. There is no independence assumption on overlapping tails. -/
theorem loss_identity (I : Finset ι) (U : ι → Finset α) (T S : Finset α) :
    (∑ x ∈ S \ T, (mass I U T S - mass I U T (S.erase x))) =
      ∑ a ∈ I.filter (fun i => U i ⊆ S), (dist T (U a))^2 := by
  simp_rw [erase_loss]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : U i ⊆ S
  · have hf : (S \ T).filter (fun x => x ∈ U i) = U i \ T := by
      ext x
      simp only [mem_filter, mem_sdiff]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hi h.1,h.2⟩,h.1⟩⟩
    simp only [ite_eq_left hi, ← sum_filter, hf, sum_const, nsmul_eq_mul, dist, sq]
  · simp [hi]

theorem mass_sq_le (I : Finset ι) (U : ι → Finset α) (T S : Finset α) :
    mass I U T S ^ 2 ≤ count I U S *
      ∑ x ∈ S \ T, (mass I U T S - mass I U T (S.erase x)) := by
  rw [loss_identity]
  have hm : mass I U T S = ∑ i ∈ I.filter (fun a => U a ⊆ S), dist T (U i) := by
    rw [sum_filter]; rfl
  rw [hm]
  exact sq_sum_le_card_mul_sum_sq

/-- Write the bounded potential in raw units. For scale k² this is M/(1+M). -/
def potential (s z : ℝ) : ℝ := z / (s + z)

theorem potential_loss {s a b : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (hab : b ≤ a) :
    s * (a-b) / (s+a)^2 ≤ potential s a - potential s b := by
  have ha : 0 ≤ a := hb.trans hab
  have hsa : 0 < s+a := by positivity
  have hsb : 0 < s+b := by positivity
  unfold potential
  calc
    _ ≤ s * (a-b) / ((s+a)*(s+b)) := by
      apply div_le_div_of_nonneg_left (mul_nonneg hs.le (sub_nonneg.mpr hab)) (by positivity)
      rw [sq]
      exact mul_le_mul_of_nonneg_left (by linarith) hsa.le
    _ = _ := by field_simp; ring

theorem potential_mono {s a b : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (hab : b ≤ a) :
    potential s b ≤ potential s a :=
  sub_nonneg.mp ((div_nonneg (mul_nonneg hs.le (sub_nonneg.mpr hab))
    (sq_nonneg _)).trans (potential_loss hs hb hab))

/-- C times the total deletion charge dominates k² times the squared potential.
No division by the count is needed, even if no tail is present. -/
theorem distance_charge (I : Finset ι) (U : ι → Finset α) (T S : Finset α)
    {s : ℝ} (hs : 0 < s) :
    s * (potential s (mass I U T S))^2 ≤
      count I U S * ∑ x ∈ S \ T, (potential s (mass I U T S) -
        potential s (mass I U T (S.erase x))) := by
  have hc : 0 ≤ count I U S := Nat.cast_nonneg _
  calc
    _ = s * (mass I U T S)^2 / (s + mass I U T S)^2 := by
      rw [potential, div_pow, mul_div_assoc]
    _ ≤ s * (count I U S * ∑ x ∈ S \ T,
        (mass I U T S - mass I U T (S.erase x))) / (s + mass I U T S)^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mass_sq_le I U T S) hs.le)
        (sq_nonneg _)
    _ = count I U S * ∑ x ∈ S \ T,
        (s * (mass I U T S - mass I U T (S.erase x)) / (s+mass I U T S)^2) := by
      simp_rw [div_eq_mul_inv, ← sum_mul, ← mul_sum]
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) hc
      exact potential_loss hs (mass_nonneg _ _ _ _) (mass_mono _ _ _ (erase_subset _ _))

end ErdosAsymptotic.Distance
