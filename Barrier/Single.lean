import Barrier.Blocks
import Asymptotic.Arrival

/-! One arrival slot on a conditional product space. The tick laws at
different points may be different. -/
noncomputable section
namespace Barrier
open Finset ErdosAsymptotic.Grid
variable {V U : Type*}

/-- A weighted alternative to the binomial estimate for equal probabilities.
Use the generating polynomial at k / sum p. -/
theorem certificate_sum (Z : Finset V) (p : V → ℝ) (hp : ∀ v, 0 ≤ p v)
    (k : ℕ) (hk : 0 < k) (c : ℝ) (hc : 0 ≤ c) :
    ∑ A ∈ Z.powersetCard k, ∏ v ∈ A, (c*k*p v) ≤ (3*c*∑ v ∈ Z, p v)^k := by
  classical
  let s := ∑ v ∈ Z, p v
  have hs : 0 ≤ s := sum_nonneg fun v _ => hp v
  change _ ≤ (3*c*s)^k
  rcases hs.eq_or_lt with hz|hz
  · refine le_trans (le_of_eq (sum_eq_zero ?_)) (by positivity)
    intro A hA
    obtain ⟨hS,hk'⟩ := mem_powersetCard.mp hA
    obtain ⟨x,hx⟩ := card_pos.mp (hk'.symm ▸ hk : 0 < A.card)
    have hx0 : p x = 0 := le_antisymm
      ((single_le_sum (f := p) (fun v _ => hp v) (hS hx)).trans_eq hz.symm) (hp x)
    exact prod_eq_zero hx (by rw [hx0,mul_zero])
  let q v := (k:ℝ)/s*p v
  have hq (v) : 0 ≤ q v := mul_nonneg (by positivity) (hp _)
  have he : ∑ v ∈ Z, q v = k := by
    dsimp [q]
    rw [← mul_sum]
    exact div_mul_cancel₀ _ hz.ne'
  have hg : ∑ A ∈ Z.powersetCard k, ∏ v ∈ A, q v ≤ (3:ℝ)^k := by
    calc
      _ ≤ ∑ A ∈ Z.powerset, ∏ v ∈ A, q v := by
        refine sum_le_sum_of_subset_of_nonneg (fun A hA =>
          mem_powerset.mpr (mem_powersetCard.mp hA).1) ?_
        exact fun A _ _ => prod_nonneg fun v _ => hq v
      _ = ∏ v ∈ Z, (1 + q v) := (prod_one_add _).symm
      _ ≤ ∏ v ∈ Z, Real.exp (q v) := prod_le_prod₀
          (fun v _ => add_nonneg zero_le_one (hq v))
          (fun v _ => by rw [add_comm]; exact Real.add_one_le_exp _)
      _ = Real.exp 1 ^ k := by rw [← Real.exp_sum,he,← Real.exp_natCast_mul,mul_one]
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  calc
    _ = (c*s)^k * ∑ A ∈ Z.powersetCard k, ∏ v ∈ A, q v := by
      rw [mul_sum]
      refine sum_congr rfl fun A hA => ?_
      have e : (c*s)^k = ∏ _v ∈ A, c*s := by rw [prod_const,(mem_powersetCard.mp hA).2]
      rw [e,← prod_mul_distrib]
      refine prod_congr rfl fun v _ => ?_
      unfold q
      field_simp
    _ ≤ (c*s)^k * 3^k := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by rw [← mul_pow]; ring_nf

variable [Fintype V] [DecidableEq V] [Fintype U] [Nonempty U]

def Burst (Z : Finset V) (L : ℕ → V → U → Prop) (x : V → U) :=
  ∃ A ⊆ Z, A.Nonempty ∧ ∀ v ∈ A, L A.card v (x v)

def Hit (Z : Finset V) (Y : V → U → Prop) (x : V → U) :=
  ∃ v ∈ Z, Y v (x v)

/-- A deadline proportional to an adaptively chosen subset size can be
replaced by an ordinary hit with loss 12*c. -/
theorem slot_bound (R : V → U → Prop) (Z : Finset V)
    (L : ℕ → V → U → Prop) (Y : V → U → Prop) (c : ℝ) (hc : 1 ≤ c)
    (cap : ∀ k : ℕ, 0 < k → ∀ v ∈ Z, probAt R v (L k v) ≤ c*k*probAt R v (Y v)) :
    joint R (Burst Z L) ≤ 12*c * joint R (Hit Z Y) := by
  classical
  let p v := probAt R v (Y v)
  let s := ∑ v ∈ Z, p v
  have hp (v) : 0 ≤ p v := (prob_bounds R v (Y v)).1
  have hs : 0 ≤ s := sum_nonneg fun v _ => hp v
  have hc' : 0 ≤ c := by linarith
  have hl : min 1 s / 2 * pr (box R) ≤ joint R (Hit Z Y) := box_hit R Y Z
  suffices hu : joint R (Burst Z L) ≤ 12*c * (min 1 s / 2 * pr (box R)) from
    hu.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  by_cases small : 3*c*s ≤ 1/2
  · have hs1 : s ≤ 1 := by nlinarith
    let event (A : Finset V) x := box R x ∧ A.Nonempty ∧ ∀ v ∈ A, L A.card v (x v)
    have bound (k : ℕ) (hk : 0 < k) :
        (∑ A ∈ Z.powersetCard k, pr (event A)) ≤ pr (box R) * (3*c*s)^k := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (certificate_sum Z p hp k hk c hc') (pr_nn _))
      rw [mul_sum]
      refine sum_le_sum fun A hA => ?_
      obtain ⟨hsA,hcard⟩ := mem_powersetCard.mp hA
      have hm : pr (event A) ≤ pr (fun x => box R x ∧ ∀ v ∈ A, L k v (x v)) := by
        rw [← hcard]
        exact pr_mono (fun _ h => ⟨h.1,h.2.2⟩)
      rw [box_inter] at hm
      exact hm.trans (mul_le_mul_of_nonneg_left (prod_le_prod₀
        (fun v _ => (prob_bounds _ _ _).1) (fun v hv => cap k hk v (hsA hv))) (pr_nn _))
    have h0 : pr (event ∅) = 0 := by simp [pr,event,bit,E]
    have hu : joint R (Burst Z L) ≤ ∑ A ∈ Z.powerset, pr (event A) := by
      apply union_bound (Q := event)
      rintro x ⟨hR,A,hAZ,he,ht⟩
      exact ⟨A,mem_powerset.mpr hAZ,hR,he,ht⟩
    rw [sum_powerset, sum_range_succ',powersetCard_zero,sum_singleton,h0,add_zero] at hu
    refine hu.trans ((sum_le_sum (fun k _ => bound (k+1) (Nat.succ_pos k))).trans ?_)
    rw [← mul_sum,min_eq_right hs1]
    refine (mul_le_mul_of_nonneg_left
      (ErdosAsymptotic.Late.geom_half (by positivity) small _) (pr_nn _)).trans ?_
    exact le_of_eq (by ring)
  · refine (joint_le _ _).trans ?_
    rw [← mul_assoc]
    apply le_mul_of_one_le_left (pr_nn _)
    rcases le_total 1 s with h|h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith

end Barrier
