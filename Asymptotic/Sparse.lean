module
public import Asymptotic.Retreat
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
namespace ErdosAsymptotic.Prefix
open Finset Distance

/-- Q is the maximum raw count in the sparse regime. -/
def cap (k Q C : ℝ) := Real.log (k + min Q C) - Real.log k

theorem cap_bounds {k Q C : ℝ} (hk : 0 < k) (hq : 0 ≤ Q) (hc : 0 ≤ C) :
    0 ≤ cap k Q C ∧ cap k Q C ≤ Real.log (k + Q) - Real.log k := by
  have hm := le_min hq hc
  have hl : k ≤ k + min Q C := le_add_of_nonneg_right hm
  exact ⟨sub_nonneg.mpr (Real.log_le_log hk hl),
    sub_le_sub (Real.log_le_log (hk.trans_le hl)
      (add_le_add (le_refl k) (min_le_left Q C))) (le_refl _)⟩

theorem cap_loss {k Q C D : ℝ} (hk : 0 < k) (hc : C ≤ Q) (h₀ : 0 ≤ D) (hd : D ≤ C) :
    C-D ≤ (k+C) * (cap k Q C - cap k Q D) := by
  have hh : 0 ≤ C := h₀.trans hd
  have h₁ : 0 < k+C := by positivity
  have h₂ : 0 < k+D := by positivity
  have he := Real.log_le_sub_one_of_pos (div_pos h₂ h₁)
  rw [Real.log_div h₂.ne' h₁.ne'] at he
  unfold cap
  rw [min_eq_right hc,min_eq_right (hd.trans hc)]
  have h := mul_le_mul_of_nonneg_left he h₁.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ h₁.ne'] at h
  linarith

theorem shift_bound (f : ℕ → ℝ) (n d : ℕ) {B : ℝ}
    (hf : ∀ j < n+d, 0 ≤ f j ∧ f j ≤ B) :
    (∑ j ∈ range n, (f (d+j) - f j)) ≤ d*B := by
  have he := sum_range_add f d n
  rw [Nat.add_comm d n, sum_range_add f n d] at he
  have h₁ : 0 ≤ ∑ j ∈ range d, f j :=
    sum_nonneg fun j hj => (hf j (by have := mem_range.mp hj; omega)).1
  have h₂ : (∑ j ∈ range d, f (n+j)) ≤ ∑ _j ∈ range d, B :=
    sum_le_sum fun j hj => (hf _ (by have := mem_range.mp hj; omega)).2
  rw [sum_const, card_range, nsmul_eq_mul] at h₂
  rw [sum_sub_distrib]
  linarith

variable {α ι : Type*} [DecidableEq α]

theorem sparse_charge {k Q r : ℝ} (hk : 0 < k) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (I : Finset ι) (U : ι → Finset α) (S : Finset α) (hc : count I U S ≤ Q) :
    let J := I.filter fun a => U a ⊆ S
    (∑ i ∈ J, ∑ a ∈ J, (1-r^((U a \ U i).card + (U i \ U a).card))) ≤
      2 * ((k + count I U S) * ∑ i ∈ J, avg r (S \ U i) (fun R =>
        cap k Q (count I U S) - cap k Q (count I U (R ∪ U i)))) := by
  intro J
  refine (trace_bound hr hr' I U S).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← avg_scale]
  refine avg_mono hr hr' fun R hR => cap_loss hk hc (count_nn I U _) ?_
  exact count_mono I U (union_subset (hR.trans sdiff_subset) (mem_filter.mp hi).2)

/-- Average the retreat gap in the ordinary mask law with a specified plant.
The two terms on the right live on the same grid, shifted by the retreat. -/
theorem gap_transfer (p r : ℝ) (V T : Finset α) (ht : T ⊆ V)
    (F : Finset α → ℝ) :
    avg p V (fun S => if T ⊆ S then
      avg r (S \ T) (fun R => F S - F (R ∪ T)) else 0) =
    p ^ T.card * (avg p (V \ T) (fun S => F (S ∪ T)) -
      avg (p*r) (V \ T) (fun R => F (R ∪ T))) := by
  rw [force p V T ht (fun S => avg r (S \ T) (fun R => F S - F (R ∪ T))),
    ← thin p r, ← avg_sub]
  congr 1
  refine sum_congr rfl fun S hS => ?_
  have he : (S ∪ T) \ T = S := by
    ext x
    have hx : x ∈ S → x ∉ T := fun h => (mem_sdiff.mp (mem_powerset.mp hS h)).2
    simp only [mem_sdiff, mem_union]
    tauto
  dsimp only
  rw [he, avg_sub, avg_const]

/-- The grid profile is arbitrary. A fixed shift d costs at most d times
the height of the cap, independent of the size of the support. -/
theorem integrated_gap {k Q : ℝ} (hk : 0 < k) (hq : 0 ≤ Q)
    (I : Finset ι) (U : ι → Finset α) (V T : Finset α)
    (p : ℕ → ℝ) (n d : ℕ) (hp : ∀ j < n+d, 0 ≤ p j ∧ p j ≤ 1) :
    let f := fun j => avg (p j) (V \ T) (fun S => cap k Q (count I U (S ∪ T)))
    (∑ j ∈ range n, (f (d+j) - f j)) ≤ d*(Real.log (k + Q) - Real.log k) := by
  intro f
  refine shift_bound f n d fun j hj => ?_
  obtain ⟨h₀,h₁⟩ := hp j hj
  have hg (S : Finset α) := cap_bounds hk hq (count_nn I U (S ∪ T))
  constructor
  · exact (avg_const (p j) (V \ T) 0).symm.trans_le
      (avg_mono h₀ h₁ (fun S _ => (hg S).1))
  · exact (avg_mono h₀ h₁ (F := fun S => cap k Q (count I U (S ∪ T)))
      (G := fun _ => Real.log (k + Q) - Real.log k) (V := V \ T)
      (fun S _ => (hg S).2)).trans_eq (avg_const _ _ _)

end ErdosAsymptotic.Prefix
