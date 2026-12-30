import Barrier.SmallCells
import Barrier.ProductBound

noncomputable section
namespace Barrier.Array
open Finset ErdosAsymptotic.Grid
variable {V X : Type} [Fintype V] [Fintype X] [DecidableEq V]
    (μ : Law X) (E : X → Finset V) (q : Channel X V) (P : V → ℕ)
    (p : X → V → ℝ) (hp : ∀ x, Product.Safe (p x))

def error (τ : Law (Finset V)) (s : ℕ) :=
  ∑ w : Tuple V s, bit (unpack s w).Nodup *
      (inclusion μ E s w - inclusion τ id s w)^2

theorem product_inclusion (s : ℕ) (w : Tuple V s) :
    inclusion (Product.mixture μ p hp) id s w =
      μ.avg (fun x => ∏ v ∈ (unpack s w).toFinset, p x v) := by
  unfold inclusion Product.mixture
  rw [Law.marginal_avg]
  congr 1
  funext x
  have e : occurs (id : Finset V → Finset V) s w =
      (fun t => bit ((unpack s w).toFinset ⊆ t)) := by
    funext t
    simp [occurs,subset_iff]
  rw [e]
  exact Product.moment _ _ _

omit [Fintype X] in
theorem product_g (T : Finset V) {n D : ℝ}
    (hq : ∀ x v, v ∈ T → q.g x v = (D*n) * p x v)
    (s : ℕ) (w : Tuple V s) (h : valid (fun v => v ∈ T) s w) (x : X) :
    (channel q s).g x w = (D*n)^s * ∏ v ∈ (unpack s w).toFinset, p x v := by
  induction s with
  | zero => simp [channel,unpack]
  | succ s ih =>
    obtain ⟨t,v⟩ := w
    simp only [valid,unpack,List.forall_mem_cons,List.nodup_cons] at h
    rw [Channel.g_next,ih t ⟨h.1.2,h.2.2⟩,hq _ _ h.2.1,pow_succ,unpack,List.toFinset_cons,
      prod_insert (by simpa using h.1.1)]
    ring

theorem retained_error (T : Finset V) {n D : ℝ} (hn : 0 < n) (hD : 0 < D)
    (hb : ∀ v ∈ T, q.base.p v = 1/(D*n^2))
    (hg : ∀ x, ∀ v ∈ T, q.g x v = (D*n)*member E v x)
    (hq : ∀ x v, v ∈ T → (q.collapse P).g x v = (D*n)*p x v)
    (s : ℕ) :
    q.deviation P μ (fun v => v ∈ T) s =
      D^s * ∑ w : Tuple V s, bit (valid (fun v => v ∈ T) s w) *
      (inclusion μ E s w - inclusion (Product.mixture μ p hp) id s w)^2 := by
  unfold Channel.deviation Law.avg
  rw [mul_sum]
  apply sum_congr rfl
  intro w _
  by_cases h : valid (fun v => v ∈ T) s w
  · obtain ⟨h₁,h₂⟩ := word_mass E T q hb hg s w h.2
    have h₃ := product_g (q.collapse P) p T hq s w h
    simp only [bit_pos h,one_mul,Channel.density,h₁,h₂,h₃,Law.mul,product_inclusion]
    have h' : (1/(D*n^2))^s * ((D*n)^s)^2 = D^s := by
      rw [← pow_mul,mul_comm s,pow_mul,← mul_pow]; congr 1; field_simp
    change _ * ((D*n)^s * _ - (D*n)^s * _) ^ 2 = D^s * _
    rw [← mul_sub,mul_pow,← mul_assoc,h']
    rfl
  · simp only [bit_neg h,zero_mul,mul_zero]

theorem all_error (T : Finset V) (s : ℕ) (h₀ : ∀ x v, v ∉ T → p x v = 0) {δ e : ℝ}
    (h : prob (μ.pair μ) (rare E T) ≤ δ) (he : 0 ≤ e)
    (hm : δ * (μ.pair μ).avg (fun z => common E z ^ (s*2)) ≤ e^2) :
    error μ E (Product.mixture μ p hp) s ≤
      (∑ w : Tuple V s, bit (valid (fun v => v ∈ T) s w) *
      (inclusion μ E s w - inclusion (Product.mixture μ p hp) id s w)^2) + e := by
  have ht := discard_bound μ E (n := 1) T (-1) h s he hm
  unfold error tailSq at *
  have hd : ∀ w, (-1:ℝ) < 1^s * inclusion μ E s w := fun w =>
    lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (mul_nonneg (by positivity) (μ.nonneg fun _ => bit_nn _))
  rw [← sub_le_iff_le_add'] at ht ⊢
  rw [← sum_sub_distrib] at ht ⊢
  refine le_trans (sum_le_sum ?_) ht
  intro w _
  by_cases hn : (unpack s w).Nodup
  · by_cases hvalid : ∀ v ∈ unpack s w, v ∈ T
    · have hw : valid (fun v => v ∈ T) s w := ⟨hn,hvalid⟩
      have hu : valid (fun _ => True) s w := ⟨hn,fun _ _ => trivial⟩
      rw [bit_pos hn,bit_pos hw,bit_pos (And.intro hw (hd w)),bit_pos (And.intro hu (hd w))]
      simp
    · push Not at hvalid
      obtain ⟨v,hv,hv'⟩ := hvalid
      have hnot : ¬valid (fun v => v ∈ T) s w := fun hh => hv' (hh.2 v hv)
      have hzero : inclusion (Product.mixture μ p hp) id s w = 0 := by
        rw [product_inclusion]
        exact (congrArg μ.avg (show (fun x => ∏ u ∈ (unpack s w).toFinset, p x u) = fun _ => 0
          from funext fun x => prod_eq_zero (List.mem_toFinset.mpr hv) (h₀ x v hv'))).trans (μ.const _)
      simp only [hzero,sub_zero,bit_neg hnot,bit_neg (show ¬ (valid (fun v => v ∈ T) s w ∧ -1 < 1^s*inclusion μ E s w) from fun hh => hnot hh.1),bit_pos hn,bit_pos
        (And.intro (show valid (fun _ => True) s w from ⟨hn,fun _ _ => trivial⟩) (hd w))]
      exact le_rfl
  · simp [valid,hn,bit]

end Barrier.Array
