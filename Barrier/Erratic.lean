import Barrier.Broad

noncomputable section
namespace Barrier.ShortCut
open Finset ErdosAsymptotic.Grid Real Plant
open scoped Classical
variable {V I C : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Rows Factory Restrict
variable (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R l : ℕ} [NeZero (size n k)] {a A η X B g : ℝ}



variable {s t : ℕ} {F : Finset V} {d : ℝ}



def erratic (n k U T R : ℕ) (g : ℝ) (x : V → Fin (size n k)) :=
  let M := run n k U R S (usual S q n g c) (span k U T) 0
  ∃ i, S.live (!c) i ∧ i ∉ usual S q n g (!c) ∧ above M (S.edge i) 0 x

def oddCost (n U R : ℕ) (A g : ℝ) :=
  A*sqrt n * exp (2*U*(R:ℝ)) * (5/2 * exp (-(g^2*n/(8*(R:ℝ)^2))))

theorem size_cap (h : Fits n k U T R) (F : Finset V) :
    velocity (speed S.fresh R) F ≤ F.card*(R:ℝ) := by
  simpa [velocity] using (sum_le_sum (s:=F) fun v _ => Nat.cast_le (α:=ℝ) |>.mpr
    (speed_le S.fresh h.nonzero v))

theorem erratic_cost (h : Fits n k U T R) (hs : Pruned q S A n η X B g)
    (hA : 0 < A) (hr : q.R = (R:ℝ)) :
    pr (erratic S q c n k U T R g) ≤ oddCost n U R A g := by
  let M := run n k U R S (usual S q n g c) (span k U T) 0
  let P i x := S.live (!c) i ∧ i ∉ usual S q n g (!c) ∧ above M (S.edge i) 0 x
  have hn : (0:ℝ) < n := by exact_mod_cast h.pos
  have h₁ := hs.irregular (!c)
  rw [hr,Board.mass] at h₁
  refine le_trans (union_bound (I:=univ) (Q:=P) ?_) ?_
  · rintro x ⟨i,hi⟩;exact ⟨i,mem_univ _,hi⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁
    (by positivity : 0 ≤ A*sqrt n * exp (2*U*(R:ℝ))))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : S.live (!c) i ∧ i ∉ usual S q n g (!c)
  · have hw : g*n ≤ |S.width q i-n| := le_of_not_gt fun hx =>
      hi.2 (mem_filter.mpr ⟨mem_univ _,hi.1,hx⟩)
    have hz : ((S.edge i).card:ℝ) ≤ n := hs.scale.size ▸ hs.reduced.sound.size i
    have hv := (size_cap S h (S.edge i)).trans (mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg _))
    refine (pr_mono (B:=above M (S.edge i) 0) (fun _ hx => hx.2.2)).trans
      ((above_cost _ _ _).trans ?_)
    rw [bit_pos hw,mul_one,unscale S hA h.pos hs hi.1,mul_right_comm (A*sqrt n) (exp _) _,
      drift S _ _ h (Nat.zero_le _)]
    · apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) ((S.side q.z (!c)).nn _))
      apply Real.exp_le_exp.mpr
      simp only [trend,Nat.cast_zero,mul_zero,zero_div,add_zero,← neg_mul,← neg_div,neg_neg]
      refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*(U:ℝ)/n)).trans_eq ?_
      field_simp
  have he : pr (P i) = 0 := by
    have hx (x) : ¬ P i x := fun h => hi ⟨h.1,h.2.1⟩
    simp [pr,bit,hx]
  change pr (P i) ≤ _
  rw [he]
  exact mul_nonneg (by positivity) (mul_nonneg ((S.side q.z (!c)).nn _) (bit_nn _))

end Barrier.ShortCut
