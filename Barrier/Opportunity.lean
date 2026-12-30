import Barrier.Envelope

noncomputable section
namespace Barrier.Rows
open Finset ErdosAsymptotic.Grid
variable {V U R : Type*} [DecidableEq V] [Fintype V] [Fintype U]
    (M : System V U R)

open scoped Classical in
def available (F : Finset V) (i : ℕ) (x : V → U) (v : V) :=
  univ.filter fun z => Completes M F i x v z

open scoped Classical in
def fee (F : Finset V) (i w : ℕ) (x : V → U) (v : V) :=
  if tailReady M F i v x then (1:ℝ)
  else min 1 (∑ z ∈ available M F i x v, chance M F i w x z)

theorem fee_offer (F : Finset V) (i w : ℕ) (x : V → U) (v : V) :
    Offers M F i w x v (fee M F i w x v) := by
  classical
  unfold fee
  split
  · rename_i h; exact ⟨le_rfl,Or.inl h⟩
  · exact ⟨min_le_left _ _,Or.inr ⟨available M F i x v,fun _ h => (mem_filter.mp h).2,
      min_le_right _ _⟩⟩

theorem rich_iff (F : Finset V) (i w : ℕ) (a n : ℝ) (x : V → U) :
    Rich M F i w a n x ↔ 4*a*n ≤ ∑ v ∈ labels M F, fee M F i w x v := by
  classical
  constructor
  · rintro ⟨b,hb,h⟩
    refine hb.trans (sum_le_sum fun v hv => ?_)
    obtain ⟨h₁,h₂⟩ := h v hv
    unfold fee
    split
    · exact h₁
    rename_i hn
    obtain ⟨Z,hZ,hb'⟩ := h₂.resolve_left hn
    refine le_min h₁ (hb'.trans (sum_le_sum_of_subset_of_nonneg ?_ ?_))
    · exact fun z hz => mem_filter.mpr ⟨mem_univ _,hZ z hz⟩
    · exact fun _ _ _ => (prob_bounds _ _ _).1
  · exact fun h => ⟨_,h,fun v _ => fee_offer M F i w x v⟩

theorem fee_predictable {F : Finset V} {i w : ℕ} {x y : V → U}
    (hy : box (fiber M F i x) y) (v : V) :
    fee M F i w y v = fee M F i w x v := by
  classical
  have he (z) (hz : z ∉ F) : reveal M i z (y z) = reveal M i z (x z) := hy z hz
  have hbox : fiber M F i y = fiber M F i x := by
    ext z u
    exact ⟨fun h hz => (h hz).trans (he z hz),fun h hz => (h hz).trans (he z hz).symm⟩
  have hy' : box (fiber M F i y) x := by rw [hbox]; exact fun _ _ => rfl
  have hav : available M F i y v = available M F i x v := by
    ext z
    simp only [available,mem_filter,mem_univ,true_and]
    have equiv (z) (hz : z ∉ F) : i < M.time z (y z) ↔ i < M.time z (x z) := by
      have hh := he z hz
      unfold reveal at hh
      omega
    constructor
    · rintro ⟨hz,ht,e,he',hc,hh,h⟩
      exact ⟨hz,(equiv z hz).mp ht,e,he',hc,hh,fun u hu hF hn =>
        keep M hy' le_rfl hF (h u hu hF hn)⟩
    · rintro ⟨hz,ht,e,he',hc,hh,h⟩
      exact ⟨hz,(equiv z hz).mpr ht,e,he',hc,hh,fun u hu hF hn =>
        keep M hy le_rfl hF (h u hu hF hn)⟩
  have hready : tailReady M F i v y = tailReady M F i v x :=
    propext ⟨early M hy' le_rfl,early M hy le_rfl⟩
  simp only [fee, hav, hready, chance, hbox]

theorem rich_of_fee (F : Finset V) (i w : ℕ) (a n : ℝ) (x : V → U) (r : V → ℝ)
    (hr : ∀ v ∈ F, 0 ≤ r v) (hf : ∀ v ∈ M.fresh, r v = 1)
    (hp : ∑ v ∈ F \ M.fresh, r v ≤ 4*a*n)
    (h : 8*a*n ≤ ∑ v ∈ F, r v * fee M F i w x v) :
    Rich M F i w a n x := by
  rw [rich_iff]
  rw [← sum_sdiff (inter_subset_left (s₁ := F) (s₂ := M.fresh)),sdiff_inter_self_left] at h
  have h₀ : (∑ v ∈ F \ M.fresh, r v * fee M F i w x v) ≤ 4*a*n := by
    refine le_trans (sum_le_sum ?_) hp
    intro v hv
    exact mul_le_of_le_one_right (hr v (mem_sdiff.mp hv).1) (fee_offer M F i w x v).1
  have he : (∑ v ∈ F ∩ M.fresh, r v * fee M F i w x v) =
      ∑ v ∈ labels M F, fee M F i w x v := by
    apply sum_congr rfl
    intro v hv
    rw [hf v (mem_inter.mp hv).2,one_mul]
  linarith only [h,h₀,he]

end Barrier.Rows
