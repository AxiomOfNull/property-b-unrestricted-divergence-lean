import Barrier.CenterEvent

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

def exponent (s t : ℕ) (v : V) :=
  -delta M s v - pr (fun z => M.time v z ≤ t ∧ s < M.time v z) / 2

def suffix (s : ℕ) (v : V) := pr (fun z => s < M.time v z)
def density (s t : ℕ) (v : V) := max (1/200:ℝ)
  (suffix M s v - 1/4*pr (fun z => M.time v z ≤ t ∧ s < M.time v z))
def boost : ℝ := 200
theorem boost_pos : 0 < boost := by unfold boost; positivity
theorem density_nn (s t : ℕ) (v : V) : 0 ≤ density M s t v :=
  le_trans (by norm_num : (0:ℝ) ≤ 1/200) (le_max_left _ _)
theorem density_boost (s t : ℕ) (v : V) : 1 ≤ density M s t v * boost := by
  unfold density boost
  linarith only [le_max_left (1/200:ℝ)
    (suffix M s v - 1/4*pr (fun z => M.time v z ≤ t ∧ s < M.time v z))]

theorem shade_base (s t u : ℕ) (K : Finset V) (a v : V) :
    E (shade M s t u K a v) ≤ density M s t v := by
  let P z := s < M.time v z
  let Q z := M.time v z ≤ t ∧ s < M.time v z
  have aux (z : Fin D) : shade M s t u K a v z ≤ bit (P z) - (1/4:ℝ)*bit (Q z) := by
    have hp : bit (pinned M s u K a v z) ≤ bit (P z) :=
      Triples.Trial.bit_under fun h => h.1
    unfold shade
    refine (mul_le_mul_of_nonneg_right hp (by split <;> norm_num)).trans ?_
    by_cases ht : M.time v z ≤ t <;> by_cases hs : s < M.time v z <;>
      norm_num [bit,P,Q,hs,ht]
  have h₁ := E_mono aux
  rw [E_sub,Plant.factor] at h₁
  exact h₁.trans (le_max_right _ _)

theorem shade_le (s t u : ℕ) (K : Finset V) (a v : V) {f : Fin D → Prop}
    (h : ∀ z, pinned M s u K a v z → f z) :
    E (shade M s t u K a v) ≤ density M s t v * boost * pr f := by
  refine le_trans (b:=pr f) ?_ (le_mul_of_one_le_left (pr_nn _) (density_boost M _ _ _))
  apply E_mono
  intro z
  unfold shade
  exact (mul_le_of_le_one_right (bit_nn _) (by split <;> norm_num)).trans
    (Triples.Trial.bit_under (h z))

end Barrier.Rows
