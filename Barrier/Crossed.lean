import Barrier.Cube
noncomputable section
namespace Barrier.Sign
open Finset ErdosAsymptotic.Grid

variable {V : Type} [DecidableEq V] [Fintype V]

def tilt (c : ℝ) (E F : Finset V) (v : V) := c * (bit (v ∈ E) - bit (v ∈ F))

omit [Fintype V] in
theorem tilt_sq {c : ℝ} (hc : c^2 ≤ 1) (E F : Finset V) (v : V) :
    tilt c E F v ^ 2 ≤ 1 := by
  by_cases he : v ∈ E <;> by_cases hf : v ∈ F <;> simp [tilt,bit,he,hf,hc]

omit [Fintype V] in
theorem tilt_nn {c : ℝ} (hc : c^2 ≤ 1) (E F G H : Finset V) (v : V) :
    3/4 ≤ 1 + tilt c E F v * tilt c G H v / 4 := by
  nlinarith [tilt_sq hc E F v,tilt_sq hc G H v,sq_nonneg (tilt c E F v + tilt c G H v)]

theorem block_prod (S : Finset V) (a : ℝ) :
    (∏ v, if v ∈ S then a else 1) = a^S.card := by
  rw [← prod_filter,filter_mem_eq_inter,univ_inter,prod_const]

theorem crossed {c : ℝ} (hc : c^2 ≤ 1) (hb : (1.1:ℝ)^2 ≤ 1+c^2/4)
    (E F G H : Finset V) (h₁ : (E ∩ F).card ≤ 1) (h₂ : (E ∩ H).card ≤ 1)
    (h₃ : (G ∩ F).card ≤ 1) (h₄ : (G ∩ H).card ≤ 1) :
    1/16 * ((1.1:ℝ)^(E ∩ G).card)^2 ≤
      ∏ v, (1 + tilt c E F v * tilt c G H v / 4) := by
  let U := (E ∪ G) ∩ (F ∪ H)
  have hn : U.card ≤ 4 := by
    rw [show U = ((E ∩ F) ∪ (E ∩ H)) ∪ ((G ∩ F) ∪ (G ∩ H)) by ext v; simp [U]; tauto]
    exact (card_union_le _ _).trans ((Nat.add_le_add (card_union_le _ _)
      (card_union_le _ _)).trans (by omega))
  have hp : (1/16:ℝ) ≤ (1/2:ℝ)^U.card :=
    (by norm_num : (1/16:ℝ) ≤ (1/2:ℝ)^4).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)
  rw [← pow_mul,mul_comm (E ∩ G).card,pow_mul]
  refine (mul_le_mul_of_nonneg_right hp (by positivity)).trans ?_
  rw [← block_prod,← block_prod,← prod_mul_distrib]
  refine prod_le_prod₀ (fun v _ => by split <;> split <;> norm_num) fun v _ => ?_
  by_cases hv : v ∈ U
  · refine le_trans ?_ (tilt_nn hc E F G H v)
    rw [ite_eq_left hv]; split <;> norm_num
  rw [ite_eq_right hv,one_mul]
  by_cases e : v ∈ E ∪ G
  · have h : v ∉ F ∪ H := fun hh => hv (mem_inter.mpr ⟨e,hh⟩)
    obtain ⟨hf,hh⟩ := not_or.mp (mt mem_union.mpr h)
    by_cases he : v ∈ E <;> by_cases hg : v ∈ G <;>
      norm_num [tilt,bit,he,hg,hf,hh] <;> linarith
  obtain ⟨he,hg⟩ := not_or.mp (mt mem_union.mpr e)
  by_cases hf : v ∈ F <;> by_cases hh : v ∈ H <;>
    norm_num [tilt,bit,he,hg,hf,hh] <;> nlinarith [sq_nonneg c]

end Barrier.Sign
