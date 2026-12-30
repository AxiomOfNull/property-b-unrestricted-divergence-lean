import Barrier.PatternBound

noncomputable section
namespace Barrier.Rows
open Finset ErdosAsymptotic.Grid
open scoped Classical
variable {V R ι : Type} [Fintype V] [DecidableEq V] {D : ℕ} [NeZero D]
    (M : System V (Fin D) R) (F : Finset V)

variable [Fintype ι] [DecidableEq ι] {b r : V → ℕ} (d u g : ℕ)
private theorem bit_mono {P Q : Prop} (h : P → Q) : bit P ≤ bit Q := by
  by_cases hp : P
  · rw [bit_pos hp,bit_pos (h hp)]
  rw [bit_neg hp];exact bit_nn _

def overhead := 16*clockLoss^4
theorem overhead_pos : 0 < overhead := by unfold overhead clockLoss; positivity

theorem keep_all (h : ι → ℕ) (a : ι → V) (hm : ∀ v, M.time v = Clock.tick (b v) (r v))
    (hr : ∀ v, 0 < r v) (hd : d ≤ u) (hh : ∀ i, h i ≤ u) (small : Fintype.card ι ≤ 4) :
    pr (Long M F d u g h a) ≤ overhead * pr (Plain M F d h a (u+g)) := by
  let K : ι → Prop := fun _ => True
  have hp := slot_bound M F d u g h a K (fun _ => True) hm hr hd hh small (fun _ _ _ _ => trivial)
  simp only [true_and,levy,K,ite_true,prod_const_one,one_mul] at hp
  refine hp.trans (mul_le_mul_of_nonneg_left (E_mono ?_) overhead_pos.le)
  intro x
  apply bit_mono
  rintro ⟨v,hv,ht⟩
  refine ⟨fun i => v ⟨i,trivial⟩,fun i j he => ?_,fun i => ht ⟨i,trivial⟩⟩
  exact congrArg Subtype.val (hv he)

def prepend (a : ι → V) (v : V) : Option ι → V
  | none => v
  | some i => a i

def tripleOnly (i : Option ι) := i ≠ none

theorem fourth_levy (a : ι → V) (v : V) (x : V → Fin D) :
    levy M F u g (prepend a v) tripleOnly x = fee M F u (u+g) x v := by
  unfold levy
  rw [prod_eq_single_of_mem none (mem_univ _)]
  · simp [tripleOnly,prepend]
  intro i _ hi
  exact ite_eq_left hi

theorem remove_slot (a : ι → V) (v : V) (G : (V → Fin D) → Prop)
    (hm : ∀ v, M.time v = Clock.tick (b v) (r v))
    (hr : ∀ v, 0 < r v) (hd : d ≤ u) (small : Fintype.card ι ≤ 3)
    (hf : ∀ x y, box (fiber M F u x) y → G x → G y) :
    pr (fun x => G x ∧ Long M F d u g (fun _ => u) (prepend a v) x) ≤
      overhead * E (fun x => fee M F u (u+g) x v *
        bit (G x ∧ Plain M F d (fun _ => u) a (u+g) x)) := by
  have hc : Fintype.card (Option ι) ≤ 4 := by rw [Fintype.card_option];omega
  refine (slot_bound M F d u g (fun _ => u) (prepend a v) tripleOnly G hm hr hd
    (fun _ => le_rfl) hc hf).trans (mul_le_mul_of_nonneg_left (E_mono ?_) overhead_pos.le)
  intro x
  rw [fourth_levy]
  apply mul_le_mul_of_nonneg_left _ (fee_nn _ _ _ _ _ _)
  apply bit_mono
  rintro ⟨hg,w,hw,ht⟩
  let e (i : ι) : {j : Option ι // tripleOnly j} := ⟨some i,Option.some_ne_none _⟩
  have hi : Function.Injective e := fun i j he => Option.some.inj (congrArg Subtype.val he)
  exact ⟨hg,w ∘ e,hw.comp hi,fun i => ht (e i)⟩

end Barrier.Rows
