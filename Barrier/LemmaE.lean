import Barrier.Cells

noncomputable section
namespace Barrier.Array
open Finset ErdosAsymptotic.Grid Real Barrier.Matrix

theorem finite_ceiling (m : ℕ) (f : ℕ → ℝ) : ∃ U : ℝ, 0 < U ∧ ∀ i < m, f i ≤ U := by
  induction m with
  | zero => exact ⟨1,one_pos,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ m ih =>
    obtain ⟨U,hU,h⟩ := ih
    refine ⟨max U (f m),hU.trans_le (le_max_left _ _),fun i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hh
    · exact le_max_right _ _
    · exact (h i hh).trans (le_max_left _ _)

theorem approximation (m : ℕ) {a K A ε : ℝ} (B : ℝ) (ha : 0 < a) (hK : 0 < K)
    (hA : 0 < A) (he : 0 < ε) :
    ∃ N : ℝ, 0 < N ∧ ∀ {X V : Type} [Fintype X] [Fintype V] [DecidableEq V]
      (μ : Law X) (E : X → Finset V) (n : ℝ),
      N ≤ n → Admissible μ E n a K A B → (∃ v, ∀ x, v ∉ E x) →
      ∃ (p : X → V → ℝ) (hs : ∀ x, Product.Safe (p x)),
        (∀ x v, p x v ≤ ε) ∧
        ∀ i < m, error μ E (Product.mixture μ p hs) (i+1) ≤ ε := by
  classical
  obtain ⟨U,hU,hcap⟩ := finite_ceiling m (fun i => momentCap (a/3) K ((i+1)*2))
  let δ := min 1 ((ε/2)^2/(2*U))
  have hd : 0 < δ := by unfold δ; positivity
  let D := 2/δ
  have hD : 1 ≤ D := (le_div_iff₀ hd).mpr (by have : δ ≤ 1 := min_le_left _ _; linarith)
  have hD' : 0 < D := by positivity
  have ht (i : ℕ) := uniform_tail (B := B) ha hK hA
    (show 0 < ε/64 / D^(i+1) by positivity) i
  choose L hL htail using ht
  let M i := D^(i+1)*L i
  have hM (i) : 0 < M i := mul_pos (by positivity) (hL i)
  let γ i := epsAxis ε (M i) i
  have hγ (i) : 0 < γ i := by have := hM i; unfold γ epsAxis; positivity
  obtain ⟨C,hC,hsm⟩ := Channel.simultaneous_smoothing m
    (show 0 < a/(3*D) by positivity) (show 0 < exp (4*a/D)*K by positivity) γ M hγ hM
  let ρ := δ / (D*A^2*((C*2:ℕ):ℝ))
  have hr : 0 < ρ := by unfold ρ; positivity
  obtain ⟨W,hW,hcol⟩ := finite_ceiling m (fun i => (1/ρ)^(i+1)*((i+1:ℕ):ℝ)^2)
  let N := max ((1/ρ)/(D*min (1/2) ε)) (W/(ε/16))
  have hN : 0 < N := by unfold N; positivity
  refine ⟨N,hN,?_⟩
  intro X V _ _ _ μ E n hn had hv
  have hn' := hN.trans_le hn
  let H := high μ E n δ
  have hcomp : Hᶜ.Nonempty := by
    obtain ⟨v,hv⟩ := hv
    refine ⟨v,mem_compl.mpr ?_⟩
    rw [show H = high μ E n δ from rfl,is_high]
    have hz : marginal μ E v = 0 := by
      unfold marginal member
      simp_rw [fun x => bit_neg (hv x),Law.const]
    rw [hz]; exact not_le_of_gt (by positivity)
  obtain ⟨q,hp,hg,hq⟩ := padding E H hcomp hn' hD' had.1 (high_size μ E hn' hd had.1)
  let J v := if v ∈ H then 1 else (0:ℕ)
  obtain ⟨P,hP,hPJ,haxis⟩ := hsm μ q (pad_exp μ E q ha hD' hq had.2.1)
    J 2 (by intro v; unfold J; split <;> decide)
  have hj (v u) (h : P v = P u) (hv : v ∈ H) : u ∈ H := by
    by_contra hn
    have hh := hPJ v u h
    simp [J,hv,hn] at hh
  let T := univ.filter (q.retain P (fun w => w ∈ H) ρ)
  have hT (v) : v ∈ T ↔ q.retain P (fun w => w ∈ H) ρ v := by simp [T]
  let p x v := if v ∈ T then (q.collapse P).g x v/(D*n) else 0
  have hsmall (x v) : p x v ≤ min (1/2) ε := by
    unfold p
    split
    · rename_i hv
      have h₀ := (div_le_iff₀ (by positivity : 0 < D*min (1/2) ε)).mp ((le_max_left _ _).trans hn)
      rw [div_le_iff₀ (by positivity)]
      exact (q.collapsed_bound P x v hr ((hT v).mp hv).2).trans (by linarith only [h₀])
    · positivity
  have hs (x) : Product.Safe (p x) := by
    intro v
    refine ⟨?_,(hsmall x v).trans (min_le_left _ _)⟩
    unfold p
    split
    · exact div_nonneg (Channel.nn _ _ _) (by positivity)
    · exact le_rfl
  have heq (x v) (hv : v ∈ T) : (q.collapse P).g x v = D*n*p x v := by
    unfold p
    rw [ite_eq_left hv,mul_div_cancel₀ _ (by positivity)]
  have hrare : prob (μ.pair μ) (rare E T) ≤ 2*δ := by
    refine (retained_rare μ E q P hn' hd hD' hr hP had.1 hp had.2.2.1 T hT).trans_eq ?_
    rw [← mul_assoc (D*A^2),show D*A^2*↑(C*2:ℕ)*ρ = δ from
      mul_div_cancel₀ _ (by positivity)]
    ring
  refine ⟨p,hs,fun x v => (hsmall x v).trans (min_le_right _ _),?_⟩
  intro i hi
  refine cell_comparison μ E q P hn' hD hr he (hL i) hp hg hj T hT p hs heq
    (fun x v hv => ite_eq_right hv) i ?_ (htail i μ E n hn' had) (haxis i hi) ?_
  · have hm := (ordinary_moment (μ.pair μ) (common E) (fun _ => by unfold common; positivity)
        _ ha had.2.1).trans (hcap i hi)
    refine (mul_le_mul hrare hm (Law.nonneg _ fun z => by unfold common; positivity)
      (by positivity)).trans ?_
    have hh := (le_div_iff₀ (by positivity : 0 < 2*U)).mp
      (show δ ≤ (ε/2)^2/(2*U) from min_le_right _ _)
    linarith only [hh]
  · rw [← mul_assoc,← mul_div_assoc,mul_one,div_le_iff₀ hn']
    have hh := (div_le_iff₀ (by positivity : 0 < ε/16)).mp ((le_max_right _ _).trans hn)
    exact (hcol i hi).trans (by linarith only [hh])

/-- The application of Lemma E. All orders up to m are simultaneous, and
the probabilities are uniformly small, even on null atoms of the mixture.
A and B may be chosen after fixing the restriction probability and before n. -/
theorem lemmaE (m : ℕ) {a K A ε : ℝ} (B : ℝ) (ha : 0 < a) (hK : 0 < K)
    (hA : 0 < A) (he : 0 < ε) :
    ∃ N : ℝ, 0 < N ∧ ∀ {X V : Type} [Fintype X] [Fintype V] [DecidableEq V]
      (μ : Law X) (E : X → Finset V) (n : ℝ),
      N ≤ n → Admissible μ E n a K A B →
      ∃ (p : X → V → ℝ) (hs : ∀ x, Product.Safe (p x)),
        (∀ x v, p x v ≤ ε) ∧
        ∀ i < m, error μ E (Product.mixture μ p hs) (i+1) ≤ ε := by
  obtain ⟨N,hN,h⟩ := approximation m B ha hK hA he
  refine ⟨N,hN,?_⟩
  intro X V _ _ _ μ E n hn had
  obtain ⟨p,hs,hp,hh⟩ := h μ (padded E) n hn
    (pad_admissible μ E (hN.trans_le hn) hA had) ⟨none,by simp [padded]⟩
  exact ⟨fun x v => p x (some v),fun x v => hs x (some v),fun x v => hp x (some v),
    fun i hi => (pad_error μ E p hs _).trans (hh i hi)⟩

end Barrier.Array
