import Barrier.PatternPrice

noncomputable section
namespace Barrier.Rows
open Finset ErdosAsymptotic.Grid
open scoped Classical
variable {V R ι : Type} [Fintype V] [DecidableEq V] {D : ℕ} [NeZero D]
    (M : System V (Fin D) R) (F : Finset V)

variable [Fintype ι] [DecidableEq ι] (d u g : ℕ) (h : ι → ℕ) (a : ι → V)
    (K : ι → Prop) [DecidablePred K] (B : (V → Fin D) → Prop)

def clockLoss := (120:ℝ)*(70*160)

theorem pattern_bound {b r : V → ℕ} (hm : ∀ v, M.time v = Clock.tick (b v) (r v))
    (hr : ∀ v, 0 < r v) (hd : d ≤ u) (hh : ∀ i, h i ≤ u) (small : Fintype.card ι ≤ 4)
    (hf : ∀ x y, box (fiber M F u x) y → B x → B y) (T : ι → Prop) :
    pr (fun x => B x ∧ Pattern M F d u g h a T x) ≤
      clockLoss^4 * E (fun x => levy M F u g a K x *
        bit (B x ∧ Plain M F d (fun i : Subtype K => h i.val) (fun i => a i.val) (u+g) x)) := by
  classical
  let S := fun v => v ∉ F
  have eq : Clock.seen b r = reveal M := by funext t v z;simp [Clock.seen,reveal,hm]
  have eq' (t : ℕ) : Clock.byTime b r t = (fun v z => M.time v z ≤ t) := by
    funext v z;simp [Clock.byTime,hm]
  have sz : Fintype.card (Subtype T) ≤ 4 :=
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans small
  refine le_trans (Clock.comparison S b r u g 160 (by decide) hr (fun i : Subtype T => K i.val) sz
    _ (fun x => B x ∧ Plain M F d (fun i : Subtype K => h i.val) (fun i => a i.val) (u+g) x) _ (levy_nn M F u g a K) ?_) ?_
  · intro x hx
    dsimp only
    rw [eq]
    simp only [eq']
    refine ⟨menus M F u h a T x,?_,?_,?_,?_⟩
    · intro i v hv
      obtain ⟨hv',ht,_⟩ := (mem_filter.mp hv).2
      exact ⟨hv',by rw [← hm];exact ht⟩
    · intro y hy hp
      exact Pattern.long hy hh hp.2
    · intro y hy hq
      exact ⟨hf x y hy hx.1, Pattern.plain hy hd hh hx.2 hq⟩
    intro y hy _
    rw [levy_predictable M F u g a K hy]
    exact Pattern.cost K hh hx.2
  refine mul_le_mul_of_nonneg_right ?_ (E_nn fun x =>
    mul_nonneg (levy_nn _ _ _ _ _ _ _) (bit_nn _))
  rw [show ((120:ℝ)*(70*↑(160:ℕ))) = clockLoss by norm_num [clockLoss]]
  exact pow_le_pow_right₀ (by norm_num [clockLoss]) sz

theorem slot_bound {b r : V → ℕ} (hm : ∀ v, M.time v = Clock.tick (b v) (r v))
    (hr : ∀ v, 0 < r v) (hd : d ≤ u) (hh : ∀ i, h i ≤ u) (small : Fintype.card ι ≤ 4)
    (hf : ∀ x y, box (fiber M F u x) y → B x → B y) :
    pr (fun x => B x ∧ Long M F d u g h a x) ≤
      16 * clockLoss^4 * E (fun x => levy M F u g a K x *
        bit (B x ∧ Plain M F d (fun i : Subtype K => h i.val) (fun i => a i.val) (u+g) x)) := by
  classical
  let Q := fun (T : Finset ι) x => B x ∧ Pattern M F d u g h a (fun i => i ∈ T) x
  refine le_trans (union_bound (I:=univ) (Q:=Q) ?_) ?_
  · rintro x ⟨hx,v,hi,ht⟩
    refine ⟨univ.filter (fun i => u < stamp M x (v i)),mem_univ _,hx,v,hi,ht,?_⟩
    intro i;simp
  refine (sum_le_sum (s:=univ) fun T _ => pattern_bound M F d u g h a K B hm hr hd hh small hf
    (fun i => i ∈ T)).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by unfold clockLoss; positivity))
    (E_nn fun x => mul_nonneg (levy_nn _ _ _ _ _ _ _) (bit_nn _))
  rw [card_univ,Fintype.card_finset]
  exact_mod_cast (show 2^Fintype.card ι ≤ 16 from pow_le_pow_right₀ (by decide) small)

end Barrier.Rows
