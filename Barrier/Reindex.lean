import Barrier.Gather
import Barrier.Exclusion
noncomputable section
namespace Barrier.Rows
open Finset ErdosAsymptotic.Grid
open scoped Classical
variable {V R ι : Type} [Fintype V] [DecidableEq V] {D : ℕ} [NeZero D]
    (M : System V (Fin D) R) (F : Finset V)

variable {I : Type}
theorem copy_fee (N : System V (Fin D) I) (hτ : M.time = N.time)
    (hc : ∀ i ∈ M.rows, ∃ j ∈ N.rows, M.edge i = N.edge j)
    (v : V) (u w : ℕ) (x : V → Fin D) : fee M F u w x v ≤ fee N F u w x v := by
  have ha : available M F u x v ⊆ available N F u x v := by
    intro z hz
    obtain ⟨ho,ht,i,hi,hh,hm,h⟩ := (mem_filter.mp hz).2
    obtain ⟨j,hj,he⟩ := hc i hi
    refine mem_filter.mpr ⟨mem_univ _,ho,hτ ▸ ht,j,hj,?_,he ▸ hm,?_⟩
    · unfold contact at *;simpa [he] using hh
    simp only [arrived,he,hτ] at h;exact h
  have hr : tailReady M F u v x → tailReady N F u v x := by
    rintro ⟨i,hi,hh,h⟩
    obtain ⟨j,hj,he⟩ := hc i hi
    refine ⟨j,hj,?_,?_⟩
    · unfold contact at *;simpa [he] using hh
    simp only [arrived,he,hτ] at h;exact h
  by_cases hn : tailReady N F u v x
  · exact (fee_offer M F u w x v).1.trans_eq (by rw [fee,ite_eq_left hn])
  rw [fee,ite_eq_right (mt hr hn),fee,ite_eq_right hn]
  apply min_le_min_left
  have hz : chance M F u w x = chance N F u w x := by
    funext z
    have ho : reveal M = reveal N := by funext t v p;simp [reveal,hτ]
    simp only [chance,fiber,ho,hτ]
  rw [hz]
  exact sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => (prob_bounds _ _ _).1)

open Arena
variable {C J : Type} {L K : ℕ}
def back (g : ℕ) (t : Fin L) (j : Fin K) := t.val-(j.val+1)*g
def indexable (G : Finset J) (Z : J → Stage V I) (L K g : ℕ) :=
  ∀ i ∈ G, (Z i).j < K ∧ (Z i).g = g ∧
    ∀ k ∈ (Z i).stops, k < L ∧ k = (Z i).start k + ((Z i).j+1)*g

variable (N : System V (Fin D) I) (A : C → Finset V)
theorem supply_cover [Fintype I] (G : Finset J) (Z : J → Stage V I) {g : ℕ}
    (hi : indexable G Z L K g) (row : I → Prop) (hτ : N.time = M.time)
    (hf : N.fresh = M.fresh)
    (hc : ∀ i ∈ N.rows, row i → ∃ j ∈ M.rows, N.edge i = M.edge j)
    {r : V → ℕ} {α n : ℝ} {x : V → Fin D}
    (h : supply N G Z r α n row (fun i => ∃ c, A c = (Z i).F) x) :
    ∃ i : C × Fin L × Fin K,
      minAt M (A i.1) (back g i.2.1 i.2.2+1) x ∧
      (∑ v ∈ A i.1 \ M.fresh, (r v:ℝ)) ≤ 4*(4*α)*n ∧
      8*(4*α)*n ≤ ∑ v ∈ A i.1, (r v:ℝ)*fee M (A i.1) (i.2.1.val+1-g) (i.2.1.val+1) x v := by
  obtain ⟨i,hm,⟨c,hA⟩,k,hk,hs,hb,ho⟩ := h
  obtain ⟨hj,he,hw⟩ := hi i hm
  obtain ⟨ht,hk'⟩ := hw _ hk
  have he' : k = (Z i).start k + ((Z i).j*g+g) := by simpa only [Nat.add_mul,one_mul] using hk'
  refine ⟨⟨c,⟨k,ht⟩,⟨_,hj⟩⟩,?_⟩
  dsimp only [back]
  rw [hA,show k-((Z i).j+1)*g = (Z i).start k by omega]
  change minAt N _ _ _ at hs
  change (∑ v ∈ (Z i).F \ N.fresh, (r v:ℝ)) ≤ _ at hb
  rw [hf] at hb
  refine ⟨by unfold minAt at *;rw [← hτ];exact hs,hb,?_⟩
  rw [he] at ho
  rw [show k+1-g = (Z i).start k+1+(Z i).j*g by omega,
    show k+1 = (Z i).start k+1+(Z i).j*g+g by omega]
  exact ho.trans (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
    (copy_fee (restrictTo N row) (Z i).F M hτ (fun j hj' =>
      hc j ((in_restrict N).mp hj').1 ((in_restrict N).mp hj').2) _ _ _ _) (Nat.cast_nonneg _))

end Barrier.Rows
