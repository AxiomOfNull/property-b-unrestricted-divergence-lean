import Barrier.GraphEnergy
import Barrier.SubsetEnergy

noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid Restrict Real Arena
open scoped Classical
variable {V I W : Type} [DecidableEq V] [Fintype V] [Fintype I] [Fintype W]

variable (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R j₀ lo hi : ℕ} [NeZero (size n k)]
    {A K α m g η X B p d ε : ℝ}

open Sign
variable (σ : Screen (I × I) W (kernel (pairBias S) univ)) {z : W → V → Bool}


def test := clear σ (S.side q.z (!c)).w (S.side q.z c).w

def relation (d : ℝ) (i j : I) :=
  i ∈ rows (!c) ∧ j ∈ rows c ∧ (S.edge j ∩ S.edge i).card = 1 ∧
    d^2 ≤ prob (σ.p (i,j)) (test S q c σ)

def blockF (d : ℝ) := side (S.side q.z c).w (relation S q rows c σ d) d
def blockE (d : ℝ) := side (S.side q.z (!c)).w (fun j i => relation S q rows c σ d i j) d

def approve (d : ℝ) (i j : I) :=
  relation S q rows c σ d i j ∧ (S.mark i j ∨ (i ∈ blockF S q rows c σ d ∧
    j ∈ blockE S q rows c σ d ∧ d ≤ part S q (!c) (blockF S q rows c σ d)))

theorem likelihood_nn (hz : Full (pairBias S) σ z) (i : I × I) (x : W) : 0 ≤ σ.L i x := by
  rw [hz.density]
  refine prod_nonneg fun v _ => ?_
  have h := abs_le.mp (bias_small (S.edge i.1) (S.edge i.2) S.fresh
    (by norm_num : |(47:ℝ)/50| ≤ 49/50) v)
  unfold pairBias
  cases z x v <;> simp [Sign.sign] <;> linarith

theorem rel_overlap {i j : I} (h : relation S q rows c σ d i j) :
    (freshSet S i ∩ freshSet S j).card ≤ 1 := by
  rw [← h.2.2.1]
  apply card_le_card
  intro v hv
  obtain ⟨hi,hj⟩ := mem_inter.mp hv
  exact mem_inter.mpr ⟨(mem_inter.mp hj).1,(mem_inter.mp hi).1⟩

theorem block_live (hd : 0 < d) :
    blockF S q rows c σ d ⊆ rows (!c) ∧ blockE S q rows c σ d ⊆ rows c := by
  constructor
  · intro i hi
    have hh := (mem_filter.mp hi).2
    by_contra hn
    have he (j) : ¬relation S q rows c σ d i j := fun h => hn h.1
    simp only [degree,bit_neg (he _),mul_zero,sum_const_zero] at hh
    exact hd.not_ge hh
  intro j hj
  have hh := (mem_filter.mp hj).2
  by_contra hn
  have he (i) : ¬relation S q rows c σ d i j := fun h => hn h.2.1
  simp only [degree,bit_neg (he _),mul_zero,sum_const_zero] at hh
  exact hd.not_ge hh

theorem approve_fresh {i j : I} {v : V} (hv : v ∈ S.fresh)
    (h : approve S q rows c σ d i j) (hc : S.edge j ∩ S.edge i = {v}) :
    i ∈ blockF S q rows c σ d ∧ j ∈ blockE S q rows c σ d ∧
    d ≤ part S q (!c) (blockF S q rows c σ d) := by
  refine h.2.resolve_left ?_
  rintro ⟨x,hx,hi,hj⟩
  have he := mem_singleton.mp (hc ▸ mem_inter.mpr ⟨hj,hi⟩ : x ∈ ({v} : Finset V))
  exact hx (he.symm ▸ hv)

end Barrier.Factory
