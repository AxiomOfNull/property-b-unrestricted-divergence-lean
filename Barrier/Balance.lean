import Barrier.LongPrice
noncomputable section
namespace Barrier.Product
open Finset Real ErdosAsymptotic.Grid Series

variable {V R Y : Type} [Fintype V] [DecidableEq V] [Fintype R] [Fintype Y]
    (π₀ : Law Y) (ν : Y → Law R) (E : Y → R → Finset V)
    (σ : Law (Finset V)) (P : Y → Finset V → Prop)

def smallList (H n : ℝ) (y : Y) := ∀ i, 0 < (ν y).p i → 1 ≤ H*n*(ν y).p i

theorem yield_bound (ν : Law R) (E : R → Finset V) (s : Finset V) :
    yieldCount ν E s ≤ (s.card:ℝ) :=
  (sum_le_sum fun v _ => label_bound ν E s v).trans_eq (Array.sum_member _)

theorem account (H n : ℝ) (hn : 0 < n) (L : ℝ)
    (bad : Y × R → Prop)
    (T : Y × R → Finset V) (W : Y × R → V × V → ℝ)
    (hw : ∀ z u, 0 ≤ W z u)
    (ht : ∀ z, ¬smallList ν H n z.1 → ¬bad z →
        T z = frequent (ν z.1) (E z.1) (anchor E z) L ∧
        W z = boxCount (ν z.1) (E z.1) (anchor E z) L)
    (hs : ∀ y s, P y s → (s.card:ℝ) ≤ n) :
    onEvent π₀ σ P (fun y => yieldCount (ν y) (E y)) ≤
      onEvent π₀ σ (fun y s => P y s ∧ smallList ν H n y)
        (fun y => yieldCount (ν y) (E y)) +
      n*prob (π₀.joint ν) bad +
      Series.moment (observation σ id (π₀.joint ν) (anchor E)) 1 +
      (π₀.joint ν).avg (fun z => σ.avg (fun s => ∑ v ∈ T z, bit (v ∈ s))) +
      n*onEvent π₀ σ P (fun y s => 1 - rate (ν y) (E y) s) +
      (π₀.joint ν).avg (fun z => σ.avg (cost2 (W z))) := by
  let K y s := bit (P y s)*yieldCount (ν y) (E y) s
  let K' y s := bit (P y s ∧ smallList ν H n y)*yieldCount (ν y) (E y) s
  let D z s := bit (P (Prod.fst z) s)*bit (Disjoint s (anchor E z))
  let G (z : Y × R) (s : Finset V) := ∑ v ∈ T z, bit (v ∈ s)
  have pt (z : Y × R) (s : Finset V) :
      K z.1 s ≤ K' z.1 s + n * bit (bad z) + ((s ∩ anchor E z).card:ℝ) +
        G z s + n*D z s + cost2 (W z) s := by
    have h₀ : 0 ≤ G z s := sum_nonneg fun _ _ => bit_nn _
    have h₁ : 0 ≤ n * bit (bad z) := mul_nonneg hn.le (bit_nn _)
    have h₂ : 0 ≤ n*D z s := mul_nonneg hn.le (mul_nonneg (bit_nn _) (bit_nn _))
    have h₃ := cost2_nn _ (hw z) s
    have h₄ : 0 ≤ K' z.1 s := mul_nonneg (bit_nn _) (sum_nonneg fun _ _ => bit_nn _)
    have h₅ : 0 ≤ ((s ∩ anchor E z).card:ℝ) := by positivity
    by_cases hp : P z.1 s
    case neg =>
      unfold K
      rw [bit_neg hp,zero_mul]
      linarith
    unfold K
    rw [bit_pos hp,one_mul]
    by_cases hq : smallList ν H n z.1
    · have hh : K' z.1 s = yieldCount (ν z.1) (E z.1) s := by
        unfold K'; rw [bit_pos (And.intro hp hq),one_mul]
      linarith
    by_cases hb : bad z
    · rw [bit_pos hb,mul_one]
      linarith [(yield_bound (ν z.1) (E z.1) s).trans (hs _ _ hp)]
    obtain ⟨he,hf⟩ := ht z hq hb
    have hc := charge (ν z.1) (E z.1) s (anchor E z) L
    unfold G D
    rw [he,hf,bit_pos hp,one_mul]
    linarith only [hc,h₁,h₄,mul_le_mul_of_nonneg_right (hs _ _ hp) (bit_nn (Disjoint s (anchor E z)))]
  have h := (π₀.joint ν).mono (fun z => σ.mono (pt z))
  have hmean (f : Y → Finset V → ℝ) :
      (π₀.joint ν).avg (fun z => σ.avg (f z.1)) = π₀.avg (fun y => σ.avg (f y)) := by
    simp only [Law.joint_avg,Law.const]
  have hd : (π₀.joint ν).avg (fun z => σ.avg (D z)) =
      onEvent π₀ σ P (fun y s => 1-rate (ν y) (E y) s) := by
    rw [Law.joint_avg]
    unfold onEvent
    congr 1
    funext y
    rw [Law.commute]
    congr 1
    funext s
    unfold D rate
    simp only [Law.mul,sub_sub_cancel]
    rfl
  simp only [Law.add,Law.const,Law.mul σ n,Law.mul (π₀.joint ν) n] at h
  rw [hmean K,hmean K',hd] at h
  rw [Series.moment,observed]
  simp only [Nat.choose_one_right,id]
  exact h

end Barrier.Product
