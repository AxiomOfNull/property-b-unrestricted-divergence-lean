import Barrier.WidthDrift

noncomputable section
namespace Barrier.Restrict
open Real Finset ErdosAsymptotic.Grid
variable {V I : Type} [DecidableEq V] [Fintype I]

namespace Board
variable (q : Rates) (s p l r : Board V I) (c : Bool)

def width (i : I) := ((s.edge i).card:ℝ) + (q.R-1)*(s.one i + s.two i)
def used (i : I) := q.n - (s.edge i).card + s.one i + s.two i
def power (i : I) (v : ℝ) := v*(s.width q i-q.n)-q.tax*s.used q i
def toll (i : I) :=
  exp (s.power q i q.t) + exp (s.power q i (-q.t)) + q.price*s.two i
def bill := ∑ i, (s.side q.z c).w i * s.toll q i

structure Motion (k e : I → ℝ) : Prop where
  gain : ∀ i, p.two i = s.two i + e i
  fixedL : ∀ i, l.two i = s.two i
  fixedR : ∀ i, r.two i = s.two i
  guard : ∀ i v, p.power q i v = s.power q i v + (v*(q.R-1)-q.tax)*k i
  left : ∀ i v, l.power q i v = s.power q i v + (-v-q.tax)*k i
  right : ∀ i v, r.power q i v = s.power q i v + (-v-q.tax)*k i

structure Moves (k : I → ℝ) : Prop where
  stay : ∀ i, (p.side q.z c).w i = (s.side q.z c).w i
  steps : ∀ i, k i = 0 ∨ k i = 1 ∨ k i = 2
  safe : ∀ i, (l.side q.z c).w i + (r.side q.z c).w i ≤ 2*(s.side q.z c).w i
  dead : ∀ i, k i = 2 → (l.side q.z c).w i + (r.side q.z c).w i = 0

variable {q s p l r c} {k e : I → ℝ}

theorem drift (h : s.Sound q.n) (hm : Motion q s p l r k e) (hw : Moves q s p l r c k) :
    avg q.θ (p.bill q c) (l.bill q c) (r.bill q c) ≤
      s.bill q c + q.price*q.θ*(∑ i, (s.side q.z c).w i * e i) := by
  have hh (i : I) :
      avg q.θ ((p.side q.z c).w i * p.toll q i)
        ((l.side q.z c).w i * l.toll q i) ((r.side q.z c).w i * r.toll q i) ≤
      (s.side q.z c).w i * s.toll q i + q.price*q.θ*((s.side q.z c).w i * e i) := by
    have h₁ (v : ℝ) (hv : v = q.t ∨ v = -q.t) :=
      q.width_unit (x:=s.power q i v) hv ((s.side q.z c).nn i) (hw.steps i) (hw.safe i) (hw.dead i)
    have h₂ := mul_nonneg (show 0 ≤ 1-q.θ by linarith [q.small])
      (mul_nonneg (sub_nonneg.mpr (hw.safe i)) (mul_nonneg q.price_pos.le (h.second i)))
    simp only [toll,hw.stay,hm.guard,hm.left,hm.right,hm.gain,hm.fixedL,hm.fixedR]
    have hp := h₁ q.t (Or.inl rfl)
    have hn := h₁ (-q.t) (Or.inr rfl)
    unfold avg at *
    linarith only [hp,hn,h₂]
  have hi := sum_le_sum (s:=univ) fun i _ => hh i
  unfold avg at hi
  simp only [sum_add_distrib,← mul_sum] at hi
  exact hi

theorem power_keep (q : Rates) (s : Board V I) (x : V) (b : Bool) (i : I) (v : ℝ) :
    (s.keep x b).power q i v =
      s.power q i v + (v*(q.R-1)-q.tax)*bit (s.hit x i) := by
  cases b <;> simp [power,width,used,keep] <;> ring

theorem power_paint (q : Rates) (s : Board V I) (x : V) (b : Bool) (i : I) (v : ℝ) :
    (s.paint x b).power q i v = s.power q i v + (-v-q.tax)*bit (s.hit x i) := by
  have hc : (((s.edge i).erase x).card:ℝ) = (s.edge i).card - bit (s.hit x i) := by
    by_cases h : s.hit x i
    · rw [bit_pos h,eq_sub_iff_add_eq]
      exact_mod_cast card_erase_add_one h
    rw [bit_neg h,erase_eq_of_notMem h,sub_zero]
  simp only [power,width,used,paint,hc]
  ring

theorem single_drift (h : s.Sound q.n) (x : V) (c : Bool) :
    avg q.θ ((s.keep x false).bill q c) ((s.paint x c).bill q c)
      ((s.paint x (!c)).bill q c) ≤ s.bill q c := by
  have hm : Motion q s (s.keep x false) (s.paint x c) (s.paint x (!c))
      (fun i => bit (s.hit x i)) (fun _ => 0) :=
    ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,power_keep _ _ _ _,power_paint _ _ _ _,power_paint _ _ _ _⟩
  have h₀ : ∀ i, bit (s.hit x i) = 0 ∨ bit (s.hit x i) = 1 := by
    intro i;unfold bit;split <;> simp
  refine (drift (c:=c) h hm ⟨fun _ => rfl,fun i => (h₀ i).imp_right Or.inl,?_,?_⟩).trans ?_
  · intro i;rw [double,kill]; exact le_of_eq (by ring)
  · intro i hi;rcases h₀ i with a|a <;> linarith
  simp

end Board
end Barrier.Restrict
