import Barrier.DiscountPlan

noncomputable section
namespace Barrier.Rows
open Finset ErdosAsymptotic.Grid
open scoped Classical
variable {V R ι : Type} [Fintype V] [DecidableEq V] {D : ℕ} [NeZero D]
    (M : System V (Fin D) R) (F : Finset V)

open Triples Plant
variable {r b : V → ℕ} {n Q H e : ℝ} {L : ℕ} {hn : 0 < velocity r F}

open ErdosAsymptotic.Colour
variable {s t u j : ℕ}

def Caught (s t u j : ℕ) (K : Finset V) (x : V → Fin D) :=
  minAt M F (s+1) x ∧ (group F (stamp M x) t).card ≤ j ∧
  ∀ v ∈ K, stamp M x v ≤ u

def pinned (s u : ℕ) (K : Finset V) (a : V) (v : V) (z : Fin D) :=
  s < M.time v z ∧ (v ∈ K → M.time v z ≤ u) ∧ (v = a → M.time v z = s+1)

def shade (s t u : ℕ) (K : Finset V) (a : V) (v : V) (z : Fin D) :=
  bit (pinned M s u K a v z) * (if M.time v z ≤ t then (3/4:ℝ) else 1)

theorem shade_nn (K : Finset V) (a v : V) (z : Fin D) :
    0 ≤ shade M s t u K a v z :=
  mul_nonneg (bit_nn _) (by split <;> norm_num)

def singleMin (s t u j : ℕ) (K : Finset V) (a : V) (x : V → Fin D) :=
  Caught M F s t u j K x ∧ stamp M x a = s+1

theorem shade_lower (K : Finset V) (a : V) (x : V → Fin D) :
    bit (singleMin M F s t u j K a x) ≤
      (4/3:ℝ)^j * ∏ v ∈ F, shade M s t u K a v (x v) := by
  by_cases h : singleMin M F s t u j K a x
  case neg =>
    rw [bit_neg h];exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => shade_nn _ _ _ _ _)
  rw [bit_pos h]
  have he (v) (hv : v ∈ F) : shade M s t u K a v (x v) =
      if stamp M x v ≤ t then (3/4:ℝ) else 1 := by
    have hp : pinned M s u K a v (x v) :=
      ⟨h.1.1.1 v hv,h.1.2.2 v,fun hh => by subst v;exact h.2⟩
    rw [shade,bit_pos hp,one_mul];rfl
  rw [prod_congr rfl he,← prod_filter,prod_const]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4/3) h.1.2.1) (by positivity))
  unfold group
  rw [← mul_pow,show (4/3:ℝ)*(3/4) = 1 by norm_num,one_pow]

theorem partial_product (f : V → Fin D → ℝ) :
    E (fun x : V → Fin D => ∏ v ∈ F, f v (x v)) = ∏ v ∈ F, E (f v) := by
  let g (v : V) z := if v ∈ F then f v z else 1
  have he (v) : E (g v) = if v ∈ F then E (f v) else 1 := by
    by_cases hv : v ∈ F
    · simp [show g v = f v by funext z;simp [g,hv],hv]
    simp [show g v = fun _ => 1 by funext z;simp [g,hv],hv]
  have ha := E_prod g
  simp_rw [he] at ha
  simpa only [g,← prod_filter,filter_mem_eq_inter,univ_inter] using ha

theorem catch_union (K : Finset V) :
    pr (Caught M F s t u j K) ≤
      (4/3:ℝ)^j * ∑ a ∈ F, ∏ v ∈ F, E (shade M s t u K a v) := by
  rw [mul_sum]
  refine le_trans (union_bound (I:=F) (Q:=singleMin M F s t u j K) ?_) ?_
  · intro x hx
    obtain ⟨a,ha,he⟩ := hx.1.2
    exact ⟨a,ha,hx,he⟩
  refine sum_le_sum fun a _ => ?_
  have he := E_mono (shade_lower M F (s:=s) (t:=t) (u:=u) (j:=j) K a)
  rw [Plant.factor,partial_product F (shade M s t u K a)] at he
  exact he

end Barrier.Rows
