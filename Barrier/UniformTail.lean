import Barrier.Unscale

noncomputable section
namespace Barrier.Array
open Finset ErdosAsymptotic.Grid Real Barrier.Matrix

variable {X V : Type} [Fintype V] [Fintype X] [DecidableEq V]
    (μ : Law X) (E : X → Finset V)

def Admissible (n a K A B : ℝ) :=
  (∀ x, ((E x).card:ℝ) ≤ n) ∧
  (μ.pair μ).avg (fun z => exp (a*common E z)) ≤ K ∧
  (∀ v, marginal μ E v ≤ A/n) ∧ tailSq μ E (fun _ => True) n 2 B = 0

omit [DecidableEq V] in
theorem singleton_tail {A n : ℝ} (hn : 0 < n) (h : ∀ v, marginal μ E v ≤ A/n) :
    tailSq μ E (fun _ => True) n 1 A = 0 := by
  refine sum_eq_zero fun w _ => ?_
  obtain ⟨t,v⟩ := w
  have e : occurs E 1 (t,v) = member E v := by
    funext x; simp [occurs,member,unpack]
  have hh : ¬(valid (fun _ => True) 1 (t,v) ∧ A < n^1*inclusion μ E 1 (t,v)) := by
    unfold inclusion
    erw [e,pow_one,mul_comm]
    exact fun he => (not_lt.mpr ((le_div_iff₀ hn).mp (h v))) he.2
  rw [bit_neg hh,zero_mul]

theorem uniform_tail {a K A B ε : ℝ} (ha : 0 < a) (hK : 0 < K) (hA : 0 < A) (he : 0 < ε)
    (i : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ {X V : Type} [Fintype V] [Fintype X] [DecidableEq V]
      (μ : Law X) (E : X → Finset V) (n : ℝ),
      0 < n → Admissible μ E n a K A B → tailSq μ E (fun _ => True) n (i+1) L ≤ ε := by
  cases i with
  | zero =>
    refine ⟨A,hA,?_⟩
    intro X V _ _ _ μ E n hn h
    exact (singleton_tail μ E hn h.2.2.1).trans_le he.le
  | succ s =>
    obtain ⟨δ,hd,h⟩ := lemmaM s ha hK he
    obtain ⟨L,hl,hh⟩ := h B
    refine ⟨L,hl,?_⟩
    intro X V _ _ _ μ E n hn h
    exact hh μ E n hn h.1 h.2.1 (h.2.2.2.trans_le hd.le)

omit [DecidableEq V] [Fintype V] in
theorem pad_marginal [DecidableEq V] {A n : ℝ} (hn : 0 < n) (hA : 0 < A)
    (h : ∀ v, marginal μ E v ≤ A/n) : ∀ v, marginal μ (padded E) v ≤ A/n := by
  rintro (_ | v)
  · unfold marginal member
    simp [bit,padded]; positivity
  · unfold marginal member
    simp only [padded,mem_image,Option.some.injEq,exists_eq_right]
    exact h v

theorem pad_admissible {A n a K B : ℝ} (hn : 0 < n) (hA : 0 < A)
    (h : Admissible μ E n a K A B) : Admissible μ (padded E) n a K A B := by
  refine ⟨fun x => ?_,?_,pad_marginal μ E hn hA h.2.2.1,?_⟩
  · simpa only [padded,card_image_of_injective _ (Option.some_injective V)] using h.1 x
  · simpa only [pad_common] using h.2.1
  · exact (pad_tail μ E n B 2).symm.trans h.2.2.2

theorem pad_error (p : X → Option V → ℝ) (hp : ∀ x, Product.Safe (p x)) (s : ℕ) :
    error μ E (Product.mixture μ (fun x v => p x (some v)) (fun x v => hp x (some v))) s ≤
      error μ (padded E) (Product.mixture μ p hp) s := by
  classical
  let f (w : Tuple (Option V) s) := bit (unpack s w).Nodup *
      (inclusion μ (padded E) s w - inclusion (Product.mixture μ p hp) id s w)^2
  have h : (∑ w : Tuple V s, f (extend s w)) ≤ ∑ w, f w := by
    rw [← sum_image (extend_inj s).injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => mul_nonneg (bit_nn _) (sq_nonneg _)
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h
  intro w _
  have he : occurs (padded E) s (extend s w) = occurs E s w := by
    funext x; simp [occurs,unpack_extend,padded]
  unfold f
  erw [product_inclusion μ (fun x v => p x (some v)) (fun x v => hp x (some v)),product_inclusion μ p hp,unpack_extend,
    List.nodup_map_iff (Option.some_injective V),List.toFinset_map]
  simp_rw [prod_image (Option.some_injective V).injOn]
  unfold inclusion
  rw [he]

end Barrier.Array
