import Barrier.Grid13
import Barrier.AdaptiveHistory
import Mathlib.Order.Interval.Finset.Fin

/-! Integer-speed clocks. There are 2N seeds. One unit in the paper may
consist of many ticks. The affine rule continues past the central window
until saturation. This keeps all long deadlines under the same cap. -/
noncomputable section
namespace Barrier.Clock
open Finset ErdosAsymptotic.Grid
variable {V : Type*} {D : ℕ} [NeZero D]

def tick (b r : ℕ) (x : Fin D) :=
  if x.val < b then 0 else (x.val - b) / r + 1

omit [NeZero D] in
theorem through {b r t : ℕ} (hr : 0 < r) (x : Fin D) :
    tick b r x ≤ t ↔ x.val < b + r*t := by
  unfold tick
  split
  · omega
  · rw [Nat.succ_le_iff,Nat.div_lt_iff_lt_mul hr,mul_comm t]
    omega

omit [NeZero D] in
theorem cdf {b r t : ℕ} (hr : 0 < r) :
    pr (fun x : Fin D => tick b r x ≤ t) = (min (b + r*t) D : ℕ) / (D : ℝ) := by
  have hc (k : ℕ) : (univ.filter (fun x : Fin D => x.val < k)).card = min k D := by
    by_cases hk : k < D
    · rw [min_eq_left hk.le]
      exact (show univ.filter (fun x : Fin D => x.val < k) = Iio (⟨k,hk⟩ : Fin D)
        by ext; simp [Fin.lt_def]) ▸ Fin.card_Iio _
    · have he : (univ.filter (fun x : Fin D => x.val < k)) = univ :=
        filter_true_of_mem fun x _ => by omega
      rw [he,card_univ,Fintype.card_fin,min_eq_right (by omega)]
  unfold pr E
  simp only [through hr,bit,← sum_filter,sum_const,nsmul_eq_mul,mul_one,hc,Fintype.card_fin]

def segment (b r t d : ℕ) (x : Fin D) := t < tick b r x ∧ tick b r x ≤ t+d

omit [NeZero D] in
theorem mass {b r t d : ℕ} (hr : 0 < r) (ht : b+r*t ≤ D) :
    pr (@segment D b r t d) = (min (r*d) (D-(b+r*t)) : ℕ) / (D:ℝ) := by
  have h := pr_split (fun x : Fin D => tick b r x ≤ t+d) (fun x => tick b r x ≤ t)
  have he : (fun x : Fin D => tick b r x ≤ t+d ∧ tick b r x ≤ t) =
      (fun x : Fin D => tick b r x ≤ t) := by funext x; apply propext; omega
  have he' : (fun x : Fin D => tick b r x ≤ t+d ∧ ¬ tick b r x ≤ t) =
      @segment D b r t d := by funext x; apply propext; unfold segment; omega
  rw [he,he',cdf hr,cdf hr,min_eq_left ht] at h
  have hm : min (b+r*(t+d)) D = b+r*t + min (r*d) (D-(b+r*t)) := by
    rw [Nat.mul_add]; omega
  rw [hm] at h
  simp only [Nat.cast_add,add_div] at h
  linarith only [h]

variable (S : V → Prop) (b r : V → ℕ)
def seen (t : ℕ) (v : V) (x : Fin D) := min (tick (b v) (r v) x) (t+1)
def byTime (t : ℕ) (v : V) (x : Fin D) := tick (b v) (r v) x ≤ t

omit [NeZero D] in
theorem live {x : V → Fin D} {v : V} {t : ℕ} (hv : S v)
    (hx : t < tick (b v) (r v) (x v)) :
    past S (seen b r) t x v = (fun u => t < tick (b v) (r v) u) := by
  ext u
  simp only [past,seen,hv,true_implies]
  omega

theorem live_prob {x : V → Fin D} {v : V} {t : ℕ} (d : ℕ) (hv : S v)
    (hx : t < tick (b v) (r v) (x v)) (hr : 0 < r v) :
    probAt (past S (seen b r) t x) v (byTime b r (t+d) v) =
      (min (r v*d) (D-(b v+r v*t)) : ℕ) / ((D-(b v+r v*t) : ℕ):ℝ) := by
  have ht : b v+r v*t ≤ D := by
    have hh := mt (through (b := b v) (t := t) hr (x v)).mpr (not_le.mpr hx)
    omega
  have h : pr (fun u : Fin D => t < tick (b v) (r v) u) =
      ((D-(b v+r v*t):ℕ):ℝ) / D := by
    have h' := pr_split (fun _ : Fin D => True) (byTime b r t v)
    simp only [true_and,byTime,not_le,cdf hr,min_eq_left ht] at h'
    rw [show pr (fun _ : Fin D => True) = 1 from by simp [pr,bit]] at h'
    rw [Nat.cast_sub ht, sub_div, div_self (by exact_mod_cast (NeZero.ne D) : (D : ℝ) ≠ 0)]
    linarith only [h']
  unfold probAt
  rw [live S b r hv hx,h]
  change pr (@segment D (b v) (r v) t d) / _ = _
  rw [mass hr ht,div_div_div_cancel_right₀ (by exact_mod_cast (NeZero.ne D) : (D:ℝ) ≠ 0)]

theorem cap {x : V → Fin D} {v : V} {t : ℕ} (d L : ℕ) (hL : 1 ≤ L)
    (hv : S v) (hx : t < tick (b v) (r v) (x v)) (hr : 0 < r v) :
    probAt (past S (seen b r) t x) v (byTime b r (t+d*L) v) ≤
      (L : ℝ) * probAt (past S (seen b r) t x) v (byTime b r (t+d) v) := by
  rw [live_prob S b r _ hv hx hr,live_prob S b r _ hv hx hr,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  generalize D - (b v + r v * t) = m
  have h : min (r v * (d * L)) m ≤ L * min (r v*d) m := by
    rw [mul_min_of_nonneg _ _ (Nat.zero_le L)]
    exact le_min ((min_le_left _ _).trans_eq (by ring))
      ((min_le_right _ _).trans (Nat.le_mul_of_pos_left m hL))
  exact_mod_cast h

/-- Actual clock comparison with exact conditional fees. No smoothness
or negligibility estimate on individual coordinates is required. -/
theorem comparison [Fintype V] [DecidableEq V] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t d A : ℕ) (hA : 1 ≤ A) (hr : ∀ v, 0 < r v)
    (keep : ι → Prop) [DecidablePred keep] (small : Fintype.card ι ≤ 4)
    (P Q : (V → Fin D) → Prop) (W : (V → Fin D) → ℝ) (hW : ∀ x, 0 ≤ W x)
    (cert : ∀ x, P x →
      let R := past S (seen b r) t x
      let Y := @byTime V D b r (t+d)
      ∃ Z : ι → Finset V,
        (∀ i, ∀ v ∈ Z i, S v ∧ t < tick (b v) (r v) (x v)) ∧
        (∀ y, box R y → P y → Adaptive Z (fun k => byTime b r (t+d*(A*k))) y) ∧
        (∀ y, box R y → Quick Z Y keep y → Q y) ∧
        (∀ y, box R y → Q y → (∏ i, KeptFee R Z Y keep i) ≤ W y)) :
    pr P ≤ (120*(70*(A:ℝ)))^Fintype.card ι * E (fun x => W x * bit (Q x)) := by
  have ha : (1:ℝ) ≤ A := by exact_mod_cast hA
  apply adaptive_history S (seen b r) t P Q W hW keep small _ (by linarith)
  intro x hx
  obtain ⟨Z,hz,h₁,h₂,h₃⟩ := cert x hx
  refine ⟨Z,fun k => byTime b r (t+d*(A*k)),byTime b r (t+d),?_,?_,h₁,h₂,h₃⟩
  · intro k l h v u hu
    exact le_trans hu (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)) _)
  · intro i k hk v hv
    obtain ⟨hs,hh⟩ := hz i v hv
    have hh' := cap S b r d (A*(70*k)) (by change 0 < A * (70*k); have : 0 < A := hA; positivity) hs hh (hr v)
    rw [show ((A*(70*k):ℕ) : ℝ) = 70*A*k by push_cast; ring] at hh'
    exact hh'

end Barrier.Clock
