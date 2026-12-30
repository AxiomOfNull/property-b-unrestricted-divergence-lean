import Barrier.RemoveSlot

noncomputable section
namespace Barrier.Rows
open Finset ErdosAsymptotic.Grid
open scoped Classical
variable {V R ι : Type} [Fintype V] [DecidableEq V] {D : ℕ} [NeZero D]
    (M : System V (Fin D) R) (F : Finset V)

def Opportunity (r : V → ℕ) (u g : ℕ) (x : V → Fin D) :=
  ∑ v ∈ F, (r v:ℝ) * fee M F u (u+g) x v

theorem opportunity_fixed {r : V → ℕ} {u g : ℕ} {x y : V → Fin D}
    (hy : box (fiber M F u x) y) :
    Opportunity M F r u g y = Opportunity M F r u g x := by
  simp only [Opportunity,fee_predictable M hy]

/-- Sum the deleted label while the low opportunity test is still present.
The random triple can depend on every exterior coordinate. -/
theorem fourth_slot [Fintype ι] [DecidableEq ι] {b r : V → ℕ} (d u g : ℕ)
    (a : ι → V) {β : ℝ} (hb : 0 ≤ β)
    (hm : ∀ v, M.time v = Clock.tick (b v) (r v))
    (hr : ∀ v, 0 < r v) (hd : d ≤ u) (small : Fintype.card ι ≤ 3) :
    (∑ v ∈ F, (r v:ℝ) * pr (fun x => Opportunity M F r u g x ≤ β ∧
      Long M F d u g (fun _ => u) (prepend a v) x)) ≤
      overhead * (β * pr (Plain M F d (fun _ => u) a (u+g))) := by
  let G := fun x => Opportunity M F r u g x ≤ β
  let Q := Plain M F d (fun _ => u) a (u+g)
  let U (x : V → Fin D) v := (r v:ℝ) * (fee M F u (u+g) x v * bit (G x ∧ Q x))
  have hf : ∀ x y, box (fiber M F u x) y → G x → G y := by
    intro x y h
    unfold G
    rw [opportunity_fixed M F h];exact id
  calc
    _ ≤ ∑ v ∈ F, overhead * E (fun x => U x v) := by
      refine sum_le_sum fun v _ => ?_
      have hh := remove_slot M F d u g a v G hm hr hd small hf
      refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (r v))).trans_eq ?_
      unfold U
      rw [exp_mul,mul_left_comm]
    _ = overhead * E (fun x => ∑ v ∈ F, U x v) := by rw [E_sum F U,mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ overhead_pos.le
      unfold pr
      rw [← exp_mul]
      refine E_mono fun x => ?_
      have he : (∑ v ∈ F, U x v) = Opportunity M F r u g x * bit (G x ∧ Q x) := by
        simp only [Opportunity,U,sum_mul,mul_assoc]
      rw [he]
      by_cases hg : G x
      · simp only [hg,true_and]
        exact mul_le_mul_of_nonneg_right hg (bit_nn _)
      rw [bit_neg (fun h : G x ∧ Q x => hg h.1),mul_zero]
      exact mul_nonneg hb (bit_nn _)

theorem promote (N : System V (Fin D) R) (hτ : M.time = N.time)
    (he : M.edge = N.edge) {v : V}
    (hc : ∀ i ∈ M.rows, contact M F v i → i ∈ N.rows)
    (u w : ℕ) (x : V → Fin D) : fee M F u w x v ≤ fee N F u w x v := by
  have ha : available M F u x v ⊆ available N F u x v := by
    intro z hz
    obtain ⟨ho,ht,i,hi,hh,hm,h⟩ := (mem_filter.mp hz).2
    refine mem_filter.mpr ⟨mem_univ _,ho,hτ ▸ ht,i,hc i hi hh,?_,he ▸ hm,?_⟩
    · unfold contact at *;simpa [he] using hh
    simp only [arrived,he,hτ] at h;exact h
  have hr : tailReady M F u v x → tailReady N F u v x := by
    rintro ⟨i,hi,hh,h⟩
    refine ⟨i,hc _ hi hh,?_,?_⟩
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

theorem fresh_cover (N : System V (Fin D) R) (hτ : M.time = N.time)
    (he : M.edge = N.edge) (hc : ∀ v ∈ N.fresh, ∀ i ∈ M.rows, contact M F v i → i ∈ N.rows)
    (r : V → ℕ) (u g : ℕ) (x : V → Fin D) :
    Opportunity M F r u g x ≤ Opportunity N F r u g x + ∑ v ∈ F \ N.fresh, (r v:ℝ) := by
  have h : F \ N.fresh = F.filter (fun v => v ∉ N.fresh) := by ext;simp
  rw [h,sum_filter,Opportunity,Opportunity,← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  by_cases hv : v ∈ N.fresh
  · rw [ite_eq_right (not_not.mpr hv),add_zero]
    exact mul_le_mul_of_nonneg_left (promote M F N hτ he (hc v hv) _ _ _) (Nat.cast_nonneg _)
  rw [ite_eq_left hv]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (fee_offer M F u (u+g) x v).1).trans
    (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (fee_nn N F _ _ _ _)))

end Barrier.Rows
