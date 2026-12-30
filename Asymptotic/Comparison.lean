module
public import Asymptotic.Uniform
public import Asymptotic.Arrival
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section
noncomputable section
namespace ErdosAsymptotic.Late

open Finset Grid
variable {α ι Ω : Type*} [DecidableEq α] [Fintype α] [Fintype ι] [Fintype Ω] [Nonempty Ω]

/-- The short event only needs candidate sets fixed before revealing the future. -/
def Short (Z : ι → Finset α) (time : Ω → ℕ) (step : ℕ) (t : α → Ω) : Prop :=
  ∃ rep : ι → α, Function.Injective rep ∧
    ∀ i, rep i ∈ Z i ∧ time (t (rep i)) ≤ step

/-- The late event allows arbitrary dependence of all sets and representatives
on the entire future outcome. -/
def Adaptive (Z : ι → Finset α) (time : Ω → ℕ) (step : ℕ) (t : α → Ω) : Prop :=
  ∃ (A : ι → Finset α) (rep : ι → α), (∀ i, A i ⊆ Z i) ∧
    Function.Injective rep ∧ (∀ i, rep i ∈ A i) ∧
    ∀ i, ∀ x ∈ A i, time (t x) ≤ 16 * step * (A i).card

theorem short_lower (small : Fintype.card ι ≤ 3) (Z : ι → Finset α)
    (time : Ω → ℕ) (step : ℕ) (rep : ι → α) (inj : Function.Injective rep)
    (hr : ∀ i, rep i ∈ Z i) :
    (∏ i, (1 - (1-E (fun w => bit (time w ≤ step)))^(quota (Z i).card))) ≤
      E (fun t => bit (Short Z time step t)) := by
  obtain ⟨D,hs,hc,hd⟩ := extract small Z rep inj hr
  simp_rw [← hc]
  rw [← hits univ D hd (fun w => time w ≤ step)]
  apply E_mono
  intro t
  by_cases h : ∀ i ∈ (univ : Finset ι), ∃ x ∈ D i, time (t x) ≤ step
  · have he (i : ι) := h i (mem_univ i)
    choose f hf ht using he
    have hfi : Function.Injective f := by
      intro i j heq
      by_contra hij
      exact disjoint_left.mp (hd hij) (hf i) (heq.symm ▸ hf j : f i ∈ D j)
    have hw : Short Z time step t := ⟨f,hfi,fun i => ⟨hs i (hf i),ht i⟩⟩
    rw [bit_pos h,bit_pos hw]
  · rw [bit_neg h]; exact bit_nn _

def validSize (p : ℝ) (n l : ℕ) : Prop :=
  (240*n*p ≤ 1/2 ∧ 0 < l) ∨ (¬ 240*n*p ≤ 1/2 ∧ l = 0)

def Cert (Z D : ι → Finset α) (time : Ω → ℕ) (step : ℕ) (p : ℝ) (t : α → Ω) : Prop :=
  Pairwise (fun i j => Disjoint (D i) (D j)) ∧
  (∀ i, validSize p (Z i).card (D i).card) ∧
  ∀ i, ∀ x ∈ D i, time (t x) ≤ 80 * step * (D i).card

theorem cert_prob (Z D : ι → Finset α) (time : Ω → ℕ) (step : ℕ) {p : ℝ}
    (hp : 0 ≤ p)
    (hcap : ∀ l : ℕ, E (fun w => bit (time w ≤ 80 * step * l)) ≤ 80*p*l) :
    E (fun t => bit (Cert Z D time step p t)) ≤ ∏ i, fee p (Z i).card (D i).card := by
  classical
  by_cases hex : ∃ t, Cert Z D time step p t
  · obtain ⟨_, hd, hv, _⟩ := hex
    let g (i : ι) (w : Ω) := bit (time w ≤ 80 * step * (D i).card)
    have he (t : α → Ω) : bit (Cert Z D time step p t) = ∏ i, ∏ x ∈ D i, g i (t x) := by
      have eq : Cert Z D time step p t ↔
          ∀ i ∈ (univ : Finset ι), ∀ x ∈ D i, time (t x) ≤ 80 * step * (D i).card := by
        simp [Cert,hd,hv]
      rw [eq]
      simp_rw [bit_all]
      rfl
    simp_rw [he]
    rw [independent_blocks univ D hd g]
    apply prod_le_prod₀
    · intro i _
      exact pow_nonneg (E_nn fun _ => bit_nn _) _
    · intro i _
      rcases hv i with ⟨h,hl⟩ | ⟨h,hl⟩
      · have hfee : fee p (Z i).card (D i).card = (80*p*(D i).card)^(D i).card := by
          unfold fee
          rw [ite_eq_left h,ite_eq_right hl.ne']
        rw [hfee]
        exact pow_le_pow_left₀ (E_nn fun _ => bit_nn _) (hcap _) _
      · have hfee : fee p (Z i).card (D i).card = 1 := by
          unfold fee
          rw [ite_eq_right h,ite_eq_left hl]
        rw [hfee, hl, pow_zero]
  · have h0 (t : α → Ω) : bit (Cert Z D time step p t) = 0 :=
      bit_neg (fun ht => hex ⟨t,ht⟩)
    simp_rw [h0, E_const]
    exact prod_nonneg fun i _ => fee_nn hp _ _

/-- Conditional comparison on a fixed early history. Small sets use a joint
union bound over disjoint certificates. For large sets we drop the late test.
No conditioning on the optimizer occurs in either direction. -/
theorem adaptive_compare (small : Fintype.card ι ≤ 3) (Z : ι → Finset α)
    (time : Ω → ℕ) (step : ℕ)
    (hcap : ∀ l : ℕ, E (fun w => bit (time w ≤ 80 * step * l)) ≤
      80 * E (fun w => bit (time w ≤ step)) * l) :
    E (fun t => bit (Adaptive Z time step t)) ≤
      4800 ^ Fintype.card ι * E (fun t => bit (Short Z time step t)) := by
  classical
  let p := E (fun w => bit (time w ≤ step))
  have hp : 0 ≤ p := E_nn fun _ => bit_nn _
  have hp' : p ≤ 1 := by
    refine le_trans ?_ (E_const (Ω := Ω) 1).le
    exact E_mono fun w => by unfold bit; split <;> norm_num
  let choices := Fintype.piFinset (fun i => (Z i).powerset)
  have hcover (t : α → Ω) (ht : Adaptive Z time step t) :
      ∃ D ∈ choices, Cert Z D time step p t := by
    obtain ⟨A,rep,hs,hi,hr,htime⟩ := ht
    obtain ⟨D,hd,hD⟩ := disjoint_deadlines small Z (fun x => time (t x)) step A hs rep hi hr htime
    let L (i : ι) := if 240*(Z i).card*p ≤ 1/2 then D i else ∅
    have hsub (i : ι) : L i ⊆ D i := by unfold L; split; exact Subset.refl _; exact empty_subset _
    refine ⟨L, Fintype.mem_piFinset.mpr fun i =>
      mem_powerset.mpr ((hsub i).trans (hD i).1), ?_, ?_, ?_⟩
    · exact fun i j hij => Disjoint.mono (hsub i) (hsub j) (hd hij)
    · intro i
      unfold L validSize
      split
      · exact Or.inl ⟨by assumption,(hD i).2.1⟩
      · exact Or.inr ⟨by assumption,card_empty⟩
    · intro i
      unfold L
      split
      · exact (hD i).2.2
      · simp
  by_cases hex : ∃ t, Adaptive Z time step t
  · obtain ⟨_,A,rep,hs,hi,hr,_⟩ := hex
    have hlow := short_lower small Z time step rep hi (fun i => hs i (hr i))
    refine (union_bound hcover).trans ?_
    refine (sum_le_sum (fun D _ => cert_prob Z D time step hp hcap)).trans ?_
    unfold choices
    rw [← prod_univ_sum (fun i => (Z i).powerset) (fun i D => fee p (Z i).card D.card)]
    refine le_trans (prod_le_prod₀
      (fun i _ => sum_nonneg fun _ _ => fee_nn hp _ _)
      (fun i _ => total_fee (Z i) hp hp')) ?_
    rw [prod_mul_distrib,prod_const,card_univ]
    exact mul_le_mul_of_nonneg_left hlow (by positivity)
  · have h0 (t : α → Ω) : bit (Adaptive Z time step t) = 0 :=
      bit_neg (fun ht => hex ⟨t,ht⟩)
    simp_rw [h0,E_const]
    exact mul_nonneg (by positivity) (E_nn fun _ => bit_nn _)

end ErdosAsymptotic.Late
