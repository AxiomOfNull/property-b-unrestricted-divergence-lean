import Barrier.Law
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Powerset

noncomputable section
namespace Barrier.Binomial
open Finset

def poly (n d : ℕ) (t h : ℝ) :=
  ∑ j ∈ range d, (n.choose j : ℝ) * t^(n-j) * (-h)^j

theorem recur (n d : ℕ) (t h : ℝ) :
    poly (n+1) (d+1) t h = t * poly n (d+1) t h - h * poly n d t h := by
  have e (j) : ((n+1).choose (j+1) : ℝ)*t^(n+1-(j+1))*(-h)^(j+1) =
      t*((n.choose (j+1):ℝ)*t^(n-(j+1))*(-h)^(j+1)) -
        h*((n.choose j:ℝ)*t^(n-j)*(-h)^j) := by
    rw [Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ_eq_sub,pow_succ (-h)]
    by_cases hj : j < n
    · conv_lhs => rw [show n-j = (n-(j+1))+1 by omega,pow_succ]
      conv_rhs => rhs; rw [show n-j = (n-(j+1))+1 by omega,pow_succ]
      ring
    rw [Nat.choose_eq_zero_of_lt (by omega : n < j+1),Nat.cast_zero]
    ring
  unfold poly
  rw [sum_range_succ',sum_range_succ' (fun j => (n.choose j:ℝ)*t^(n-j)*(-h)^j)]
  simp only [e,sum_sub_distrib,← mul_sum,Nat.choose_zero_right,Nat.cast_one,Nat.sub_zero,pow_zero]
  rw [pow_succ]
  ring

theorem taylor (n d : ℕ) {t h : ℝ} (hh : 0 ≤ h) (ht : h ≤ t) (hu : t ≤ 1) :
    |(t-h)^n - poly n d t h| ≤ (n.choose d:ℝ)*h^d := by
  induction n generalizing d with
  | zero =>
    cases d with
    | zero => simp [poly]
    | succ d =>
      rw [poly,sum_range_succ']
      simp [Nat.choose_eq_zero_of_lt (Nat.succ_pos _)]
  | succ n ih =>
    cases d with
    | zero =>
      simp only [poly,range_zero,sum_empty,sub_zero,Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul]
      rw [abs_of_nonneg (pow_nonneg (by linarith) _)]
      exact pow_le_one₀ (by linarith) (by linarith)
    | succ d =>
      rw [recur,pow_succ,show (t-h)^n*(t-h)-(t*poly n (d+1) t h-h*poly n d t h) =
        t*((t-h)^n-poly n (d+1) t h) - h*((t-h)^n-poly n d t h) by ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (hh.trans ht),abs_of_nonneg hh]
      refine (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hu).trans (ih (d+1)))
        (mul_le_mul_of_nonneg_left (ih d) hh)).trans_eq ?_
      rw [Nat.choose_succ_succ,Nat.cast_add,pow_succ]
      ring

variable {V : Type} [DecidableEq V]

theorem count_supersets (s A : Finset V) (ha : A ⊆ s) (j : ℕ) :
    ((s.powersetCard (A.card+j)).filter (fun B => A ⊆ B)).card =
    (s.card-A.card).choose j := by
  rw [← card_sdiff_of_subset ha,← card_powersetCard]
  apply card_bij' (fun B _ => B \ A) (fun C _ => A ∪ C)
  · intro B hb
    obtain ⟨hb,h⟩ := mem_filter.mp hb
    obtain ⟨hs,he⟩ := mem_powersetCard.mp hb
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hs (Subset.refl _),
      by rw [card_sdiff_of_subset h,he]; omega⟩
  · intro C h
    obtain ⟨hs,he⟩ := mem_powersetCard.mp h
    have hd : Disjoint A C := disjoint_left.mpr fun _ hA hc => (mem_sdiff.mp (hs hc)).2 hA
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset ha (hs.trans sdiff_subset),
      by rw [card_union_of_disjoint hd,he]⟩,subset_union_left⟩
  · intro B hb
    exact union_sdiff_of_subset (mem_filter.mp hb).2
  · intro C hc
    have hs := (mem_powersetCard.mp hc).1
    ext v
    by_cases hv : v ∈ C
    · simp [hv,(mem_sdiff.mp (hs hv)).2]
    · simp [hv]

theorem nest (s : Finset V) (k j : ℕ) (a : Finset V → ℝ) :
    ∑ B ∈ s.powersetCard (k+j), ∑ A ∈ B.powersetCard k, a A =
      (s.card-k).choose j * ∑ A ∈ s.powersetCard k, a A := by
  classical
  have he (B : Finset V) (h : B ∈ s.powersetCard (k+j)) :
      B.powersetCard k = (s.powersetCard k).filter (fun A => A ⊆ B) := by
    ext A
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun ⟨h₁,h₂⟩ => ⟨⟨h₁.trans (mem_powersetCard.mp h).1,h₂⟩,h₁⟩,fun h => ⟨h.2,h.1.2⟩⟩
  rw [sum_congr rfl (fun B h => congrArg (fun t => ∑ A ∈ t, a A) (he B h))]
  simp only [sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun A h => ?_
  obtain ⟨hs,hk⟩ := mem_powersetCard.mp h
  rw [← sum_filter,sum_const,nsmul_eq_mul,← hk,count_supersets _ _ hs]

end Barrier.Binomial
