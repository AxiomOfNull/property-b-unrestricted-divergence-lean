import Barrier.ShadePrice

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

def width (s u : ℕ) := ((u-s:ℕ):ℝ)
def unitFee (D : ℕ) (r : V → ℕ) (v : V) := boost*(r v:ℝ)/D
def baseFee (D s u : ℕ) (r : V → ℕ) (K : Finset V) (v : V) :=
  if v ∈ K then 1/width s u else unitFee D r v

def labelFee (D s u : ℕ) (r : V → ℕ) (v : V) := boost*(r v:ℝ)*width s u/D

theorem shade_charge (ht : Band M b r L) (hs : s < u) (hu : u ≤ L)
    (K : Finset V) (a v : V) :
    E (shade M s t u K a v) ≤ density M s t v *
      (if v ∈ K then labelFee D s u r v else 1) *
      (if v = a then baseFee D s u r K v else 1) := by
  have hw : 0 < width s u := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hs)
  have hD : (0:ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hnn : 0 ≤ density M s t v * boost :=
    zero_le_one.trans (density_boost _ _ _ _)
  by_cases ha : v = a
  · have he := shade_le M s t u K a v (f:=fun z => M.time v z = s+1)
      (fun z hh => hh.2.2 ha)
    refine (he.trans (mul_le_mul_of_nonneg_left (ht.atom (hs.le.trans hu) v) hnn)).trans_eq ?_
    rw [if_pos ha,baseFee]
    by_cases hk : v ∈ K
    · rw [if_pos hk,if_pos hk,labelFee];field_simp
    rw [if_neg hk,if_neg hk,unitFee];ring
  rw [if_neg ha,mul_one]
  by_cases hk : v ∈ K
  · have he := shade_le M s t u K a v (f:=fun z => M.time v z ≤ u ∧ s < M.time v z)
      (fun z hh => ⟨hh.2.1 hk,hh.1⟩)
    rw [present M ht hs.le hu v] at he
    rw [if_pos hk,labelFee,width]
    exact he.trans_eq (by ring)
  rw [if_neg hk,mul_one]
  exact shade_base _ _ _ _ _ _ _

theorem catch_fixed (ht : Band M b r L) (hs : s < u) (hu : u ≤ L)
    {K : Finset V} (hk : K ⊆ F) :
    pr (Caught M F s t u j K) ≤ (4/3:ℝ)^j *
      ((∏ v ∈ F, density M s t v)*(∏ v ∈ K, labelFee D s u r v) *
        ∑ v ∈ F, baseFee D s u r K v) := by
  refine (catch_union M F K).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun a ha => ?_
  refine (prod_le_prod₀ (fun v _ => E_nn (shade_nn M K a v))
    (fun v _ => shade_charge M (t:=t) ht hs hu K a v)).trans_eq ?_
  rw [prod_mul_distrib,prod_mul_distrib,← prod_filter,filter_mem_eq_inter,
    inter_eq_right.mpr hk,prod_ite_eq',if_pos ha]

end Barrier.Rows
