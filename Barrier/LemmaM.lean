import Barrier.Spare

noncomputable section
namespace Barrier.Array
open ErdosAsymptotic.Grid Finset Real Barrier.Matrix

theorem ordinary_moment {X : Type} [Fintype X] (μ : Law X) (S : X → ℝ)
    (hs : ∀ z, 0 ≤ S z) {a K : ℝ} (k : ℕ) (ha : 0 < a)
    (hm : μ.avg (fun z => exp (a*S z)) ≤ K) :
    μ.avg (fun z => S z^k) ≤ momentCap (a/3) K k := by
  have h (z) : S z^k ≤ (((k:ℝ)+1)/(a/3))^k * exp (a/3) * exp (a*S z) := by
    have hn := hs z
    have he : 1 ≤ exp (a/3*S z) := one_le_exp (by positivity)
    have hh := Law.poly_exp k (show 0 < a/3 by positivity) hn
    rw [show 3*(a/3) = a by ring] at hh
    refine le_trans ?_ hh
    exact (pow_le_pow_left₀ hn (by linarith : S z ≤ 1+S z) k).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ he))
  refine (μ.mono h).trans ?_
  rw [Law.mul]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

theorem kept_small {V X : Type} [Fintype V] [Fintype X] (μ : Law X)
    (E : X → Finset V) (J : V → Prop) (n L : ℝ) (s) :
    tailSq μ E J n s L ≤ tailSq μ E (fun _ => True) n s L := by
  refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  by_cases h : valid J s w ∧ L < n^s * inclusion μ E s w
  · rw [bit_pos h,bit_pos (And.intro (show valid (fun _ => True) s w from
      ⟨h.1.1,fun _ _ => trivial⟩) h.2)]
  rw [bit_neg h]; exact bit_nn _

/-- Finite, uniform Lemma M for *actual* inclusion arrays of arbitrary laws
on sets of size at most n. Entries at repeated tuples are dropped. The
cutoffs do not depend on n, the family, the ambient set or the weights. -/
theorem lemmaM (s : ℕ) {a K ε : ℝ} (ha : 0 < a) (hK : 0 < K) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L₂ : ℝ, ∃ L : ℝ, 0 < L ∧
      ∀ {V X : Type} [Fintype X] [Fintype V] [DecidableEq V]
        (μ : Law X) (E : X → Finset V) (n : ℝ),
        0 < n → (∀ x, ((E x).card:ℝ) ≤ n) →
        (μ.pair μ).avg (fun z => exp (a*common E z)) ≤ K →
        tailSq μ E (fun _ => True) n 2 L₂ ≤ δ →
        tailSq μ E (fun _ => True) n (s+2) L ≤ ε := by
  let U := momentCap (a/3) K ((s+2)*2)
  have hU : 0 < U := by unfold U momentCap; positivity
  let d := (ε/2)^2/U
  have hd : 0 < d := by unfold d; positivity
  let D := 2/d
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨t,ht,h⟩ := all_orders s (show 0 < a/(3*D) by positivity)
    (show 0 < exp (4*a/D)*K by positivity) (show 0 < D^(s+2)*(ε/2) by positivity)
  refine ⟨t/D^2,by positivity,fun L₂ => ?_⟩
  obtain ⟨l,hl,h⟩ := h (D^2*L₂)
  refine ⟨l/D^(s+2),by positivity,?_⟩
  intro V X _ _ _ μ E n hn hs hm h₂
  let F := padded E
  have hsize (x) : ((F x).card:ℝ) ≤ n := by
    simpa only [F,padded,card_image_of_injective _ (Option.some_injective V)] using hs x
  have hmoment : (μ.pair μ).avg (fun z => exp (a * common F z)) ≤ K := by
    simpa only [F,pad_common] using hm
  let J := high μ F n d
  have hc : Jᶜ.Nonempty := by
    refine ⟨none,mem_compl.mpr ?_⟩
    rw [is_high]
    have eq : marginal μ F none = 0 := by
      unfold marginal member
      simp [bit,F,padded]
    rw [eq]; exact not_le_of_gt (by positivity)
  obtain ⟨q,hp,hg,hc'⟩ := padding F J hc hn hD hsize (high_size μ F hn hd hsize)
  have hsmall : test μ q (fun v => v ∈ J) 2 (D^2*L₂) ≤ t := by
    rw [test_eq μ F J q hn hD hp hg]
    rw [pad_tail] at h₂
    exact (mul_le_mul_of_nonneg_left ((kept_small μ F _ _ _ _).trans h₂)
      (sq_nonneg D)).trans_eq (mul_div_cancel₀ _ (by positivity))
  have hbound := h μ q _ (pad_exp μ F q ha hD hc' hmoment) hsmall
  have hlarge : tailSq μ F (fun v => v ∈ J) n (s+2) (l/D^(s+2)) ≤ ε/2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < D^(s+2))
    rw [← test_eq μ F J q hn hD hp hg,mul_div_cancel₀ _ (by positivity)]
    exact hbound
  have hM : d * (μ.pair μ).avg (fun z => common F z ^ ((s+2)*2)) ≤ (ε/2)^2 :=
    (mul_le_mul_of_nonneg_left (ordinary_moment _ _ (fun z => by unfold common; positivity)
      _ ha hmoment) hd.le).trans_eq (div_mul_cancel₀ _ hU.ne')
  rw [pad_tail]
  refine (discard_total μ F hn hd hsize _ _ (by positivity) hM).trans ?_
  exact (add_le_add_left hlarge _).trans_eq (by ring)

end Barrier.Array
