import Barrier.UnitPrice

noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid Restrict Real Arena
open scoped Classical
variable {V I W : Type} [DecidableEq V] [Fintype V] [Fintype I] [Fintype W]

variable (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R j₀ lo hi : ℕ} [NeZero (size n k)]
    {A K α m g η X B p d ε : ℝ}

theorem unique_sum {T : Finset (V × I)} (F : Finset V) (u : V × I → ℝ) (b : I → ℝ)
    (hb : ∀ j, 0 ≤ b j)
    (h : ∀ y ∈ T, S.edge y.2 ∩ F = {y.1} ∧ u y ≤ b y.2) :
    ∑ y ∈ T, u y ≤ ∑ j, b j := by
  have hinj : Set.InjOn Prod.snd (T : Set (V × I)) := by
    intro i hi j hj hh
    have h₁ := (h _ hi).1
    have h₂ := (h _ hj).1
    rw [show i.2 = j.2 from hh,h₂] at h₁
    exact Prod.ext (singleton_injective h₁.symm) hh
  refine le_trans (sum_le_sum fun y hy => (h y hy).2) ?_
  rw [← sum_image hinj]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hb j

def coefficient (A : ℝ) (j₀ : ℕ) := ((j₀:ℝ)+1)*costUnit A j₀

theorem coefficient_nn (A : ℝ) (j₀ : ℕ) : 0 ≤ coefficient A j₀ :=
  mul_nonneg (by positivity) (unit_nn _ _)

theorem total_charge (n j₀ : ℕ) (A : ℝ)
    (f : I → I → ℝ) (hf : ∀ i j, 0 ≤ f i j)
    (T : I × ℕ → Finset (V × I)) (u : I × ℕ → V × I → ℝ)
    (h : ∀ x ∈ family rows c j₀, ∀ y ∈ T x,
      S.edge y.2 ∩ S.edge x.1 = {y.1} ∧
      tracePrice ((n:ℝ)/2) (height j₀) * u x y / ((n:ℝ)/2)^2 ≤ costUnit A j₀ *
        ((S.side q.z (!c)).w x.1 * (S.side q.z c).w y.2 * f x.1 y.2)) :
    (∑ x ∈ family rows c j₀, tracePrice ((n:ℝ)/2) (height j₀) *
      (∑ y ∈ T x, u x y) / ((n:ℝ)/2)^2) ≤ coefficient A j₀ * duo S q c f := by
  let price i j := costUnit A j₀ * ((S.side q.z (!c)).w i * (S.side q.z c).w j * f i j)
  have hn (i j) : 0 ≤ price i j := mul_nonneg (unit_nn _ _)
    (mul_nonneg (mul_nonneg ((S.side q.z (!c)).nn i) ((S.side q.z c).nn j)) (hf i j))
  calc
    _ ≤ ∑ x ∈ family rows c j₀, ∑ j, price x.1 j := by
      refine sum_le_sum fun x hx => ?_
      rw [mul_sum,div_eq_mul_inv,sum_mul]
      refine unique_sum S (S.edge x.1) _ _ (hn x.1) ?_
      intro y hy
      rw [← div_eq_mul_inv]
      exact h x hx y hy
    _ ≤ ∑ x ∈ (univ : Finset I) ×ˢ range (j₀+1), ∑ j, price x.1 j := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => sum_nonneg fun j _ => hn x.1 j)
      intro x hx
      exact mem_product.mpr ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le
        (mem_Icc.mp (mem_product.mp hx).2).2)⟩
    _ = _ := by
      rw [sum_product]
      simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
        coefficient,duo,Sign.bill,mul_sum,price,mul_assoc]

end Barrier.Factory
