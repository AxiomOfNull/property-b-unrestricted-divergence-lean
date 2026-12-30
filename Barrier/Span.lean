import Barrier.Bill

noncomputable section
namespace Barrier.Plant
open Finset ErdosAsymptotic.Grid
variable {V R : Type} [Fintype V] [DecidableEq V] (T : Finset R) (A : R → Finset V)
  (r : V → ℝ) (S : Finset V)

def spanSet := (ready T A S).biUnion A

omit [Fintype V] in
theorem ds (hr : ∀ v, 1 ≤ r v) (P : Finset V) (j : R) :
    ((A j \ P).card:ℝ) ≤ dist A r P j := by
  simpa [dist] using (sum_le_sum (s:=A j \ P) (fun v _ => hr v))

omit [Fintype V] in
theorem large (hr : ∀ v, 1 ≤ r v) (i : R) :
    ((spanSet T A S).card:ℝ) ≤ (A i).card + load T A (dist A r (A i)) S := by
  let G j := A j \ A i
  have hs : spanSet T A S ⊆ A i ∪ (ready T A S).biUnion G := by
    intro v hv
    by_cases hh : v ∈ A i
    · exact mem_union_left _ hh
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hv
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_sdiff.mpr ⟨h,hh⟩⟩)
  have h := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  refine le_trans (b := ((A i).card:ℝ) + ∑ j ∈ ready T A S, ((G j).card:ℝ))
    (by exact_mod_cast h) (by gcongr; exact sum_le_sum fun j _ => ds A r hr _ j)

def expenses (b : ℝ) := ∑ i ∈ ready T A S, bill T A r b S i
theorem nonneg (hr : ∀ v, 0 ≤ r v) {b : ℝ} (hb : 0 < b) :
    0 ≤ expenses T A r S b := sum_nonneg fun _ _ => bill_nn T A r hr hb S _

theorem lower (hr : ∀ v, 1 ≤ r v) {n u : ℝ} (hn : 0 < n) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hs : ∀ i ∈ T, ((A i).card:ℝ) ≤ n)
    (hw : n + u*n^2 ≤ (spanSet T A S).card) (i : R) (hi : i ∈ ready T A S) :
    n^2*(u/2)^2 ≤ (ready T A S).card * price T A r (n^2) S i := by
  have hr' (v) := zero_le_one.trans (hr v)
  have h₁ := scale T A r hr' (by positivity : 0 < n^2) hi
  let M := load T A (dist A r (A i)) S
  have hM : u*n^2 ≤ M := by
    unfold M; linarith only [hw,large T A r S hr i,hs i (mem_filter.mp hi).1]
  have hp : 0 ≤ M := le_trans (by positivity) hM
  have h₂ : u/2 ≤ M/(n^2+M) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hM,mul_le_of_le_one_left hp hu']
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity)) h₁

theorem paid_large (hr : ∀ v, 1 ≤ r v) {n u : ℝ} (hn : 0 < n) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hs : ∀ i ∈ T, ((A i).card:ℝ) ≤ n)
    (hw : n + u*n^2 ≤ (spanSet T A S).card) (hne : (ready T A S).Nonempty) :
    n^2*(u/2)^2 ≤ expenses T A r S (n^2) := by
  have hh := sum_le_sum (s:=ready T A S) (lower T A r S hr hn hu hu' hs hw)
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hh
  refine (le_of_mul_le_mul_left hh (by exact_mod_cast card_pos.mpr hne)).trans ?_
  exact sum_le_sum fun i _ =>
    (covers T A r (fun v => zero_le_one.trans (hr v)) (by positivity) S i).1

end Barrier.Plant
