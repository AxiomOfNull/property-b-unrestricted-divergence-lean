import Asymptotic.Uniform
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp

/-! A direct replacement for the two changes of measure in Section 9.
Tilt the *protected count* in the same potential as the common signed
walk. The tree need not be probabilistically independent across rows. -/
noncomputable section
namespace Barrier.Restrict
open Real Finset ErdosAsymptotic.Grid

def avg (η a b c : ℝ) := η*a + ((1-η)/2)*(b+c)

theorem tilt {z : ℝ} (h : -1/2 ≤ z) : exp (z-2*z^2) ≤ 1+z := by
  apply le_of_mul_le_mul_right _ (exp_pos (-z+2*z^2))
  rw [← exp_add,show z-2*z^2+(-z+2*z^2) = 0 by ring,exp_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith))
  linarith only [mul_nonneg (sq_nonneg z) (show 0 ≤ 2*z+1 by linarith)]

theorem protect {b : ℝ} (hb : 0 ≤ b) (h : b ≤ 1/2) : exp b ≤ 1+2*b := by
  apply le_of_mul_le_mul_right _ (exp_pos (-b))
  rw [← exp_add,add_neg_cancel,exp_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith))
  nlinarith

variable {I : Type} [Fintype I]
structure Side (I : Type) where
  w : I → ℝ
  marks : I → ℝ
  nn : ∀ i, 0 ≤ w i

def total (s : Side I) := ∑ i, s.w i
def premium (b : ℝ) (s : Side I) := ∑ i, s.w i * exp (b*s.marks i)
def hedge (b : ℝ) (s : Side I) (x v : ℝ) := exp (x-2*v) * (1+premium b s)

/-- The three children are protection, assigning this sign, and
assigning the other sign. z=0 allows arbitrary pair responses with
nonpositive row-wise drift, including death of a double hit. -/
structure Response (z : ℝ) (s p l r : Side I) : Prop where
  stay : ∀ i, p.w i = s.w i
  left : ∀ i, l.marks i = s.marks i
  right : ∀ i, r.marks i = s.marks i
  rule : ∀ i, (p.marks i = s.marks i ∧ l.w i + r.w i ≤ 2*s.w i ∧
    (z = 0 ∨ l.w i = r.w i)) ∨
    (p.marks i = s.marks i + 1 ∧ l.w i = 2*s.w i ∧ r.w i = 0 ∧ 0 < z)

variable {s p l r : Side I} {b z η : ℝ}

theorem one_row (h : Response z s p l r) (he : 0 < η) (he' : η ≤ 1/2)
    (hb : 0 ≤ b) (hb' : b ≤ 1/2) (hz : 0 ≤ z) (hz' : z ≤ 1/2)
    (hmin : 0 < z → 4*η*b ≤ z) (i : I) :
    avg η (p.w i * exp (b*p.marks i))
      ((1-z)*(l.w i*exp (b*l.marks i))) ((1+z)*(r.w i*exp (b*r.marks i))) ≤
      s.w i*exp (b*s.marks i) := by
  rw [h.stay,h.left,h.right]
  have hn := s.nn i
  have hp := exp_pos (b*s.marks i)
  rcases h.rule i with ⟨hm,hh,hh'⟩ | ⟨hm,hl,hr,h₀⟩
  · rw [hm]
    have hsum : (1-z)*l.w i + (1+z)*r.w i ≤ 2*s.w i := by
      rcases hh' with hzz|hww
      · rw [hzz]; linarith
      · rw [hww] at hh ⊢; linarith
    unfold avg
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum hp.le)
      (show 0 ≤ 1-η by linarith)]
  · rw [hm,hl,hr,mul_add,mul_one,exp_add]
    have hpay : η * exp b + (1-η)*(1-z) ≤ 1 := by
      nlinarith only [mul_le_mul_of_nonneg_left (protect hb hb') he.le,
        hmin h₀,mul_le_mul_of_nonneg_right he' hz]
    unfold avg
    linarith only [mul_le_mul_of_nonneg_right hpay (mul_nonneg hn hp.le)]

theorem hedged (h : Response z s p l r) (he : 0 < η) (he' : η ≤ 1/2)
    (hb : 0 ≤ b) (hb' : b ≤ 1/2) (hz : 0 ≤ z) (hz' : z ≤ 1/2)
    (hmin : 0 < z → 4*η*b ≤ z) (x v : ℝ) :
    avg η (hedge b p x v) (hedge b l (x-z) (v+z^2)) (hedge b r (x+z) (v+z^2)) ≤
      hedge b s x v := by
  have hh := sum_le_sum (s:=univ) (fun i _ => one_row h he he' hb hb' hz hz' hmin i)
  unfold avg at hh
  simp only [sum_add_distrib,← mul_sum] at hh
  change η*premium b p + (1-η)/2*((1-z)*premium b l+(1+z)*premium b r) ≤ premium b s at hh
  have hn (t : Side I) : 0 ≤ 1+premium b t := add_nonneg zero_le_one
    (sum_nonneg fun i _ => mul_nonneg (t.nn _) (exp_pos _).le)
  have ht : exp (x-z-2*(v+z^2)) ≤ exp (x-2*v)*(1-z) := by
    rw [show x-z-2*(v+z^2) = (x-2*v)+(-z-2*(-z)^2) by ring,exp_add,sub_eq_add_neg 1]
    exact mul_le_mul_of_nonneg_left (tilt (by linarith)) (exp_pos _).le
  have hu : exp (x+z-2*(v+z^2)) ≤ exp (x-2*v)*(1+z) := by
    rw [show x+z-2*(v+z^2) = (x-2*v)+(z-2*z^2) by ring,exp_add]
    exact mul_le_mul_of_nonneg_left (tilt (by linarith)) (exp_pos _).le
  have h₁ := add_le_add (mul_le_mul_of_nonneg_right ht (hn l)) (mul_le_mul_of_nonneg_right hu (hn r))
  unfold avg hedge
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1-η by linarith),
    mul_le_mul_of_nonneg_left hh (exp_pos (x-2*v)).le]

def credit (s : Side I) := (4-total s)*total s
def fee (s l r : Side I) :=
  2*(2*total s-total l-total r)+(total l-total s)^2+(total r-total s)^2

theorem potential_drop (h : Response z s p l r) (he : η ≤ 1/2) (hs : total s ≤ 1) :
    avg η (credit p) (credit l) (credit r) + fee s l r / 4 ≤ credit s ∧ 0 ≤ fee s l r := by
  have hp : total p = total s := sum_congr rfl fun i _ => h.stay i
  have hl : total l + total r ≤ 2*total s := by
    unfold total
    rw [← sum_add_distrib,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rcases h.rule i with ⟨_,hh,_⟩|⟨_,hh,h',_⟩
    · exact hh
    rw [hh,h',add_zero]
  have hpos : 0 ≤ fee s l r := by
    unfold fee
    linarith [sq_nonneg (total l-total s),sq_nonneg (total r-total s)]
  refine ⟨?_,hpos⟩
  have h₂ : fee s l r ≤ 2*credit s-credit l-credit r := by
    unfold fee credit
    linarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hl)]
  unfold avg
  rw [show credit p = credit s by unfold credit;rw [hp]]
  linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 1-η by linarith),
    mul_le_mul_of_nonneg_right he hpos]

structure Node (I : Type) [Fintype I] where
  pos : Side I
  neg : Side I
  extra : ℝ
  nonneg : 0 ≤ extra
  bound : total pos ≤ 2
  bound' : total neg ≤ 2

def fuel (s : Node I) := credit s.pos + credit s.neg + s.extra
def score (b : ℝ) (s : Node I) (x v : ℝ) :=
  fuel s + v + hedge b s.pos x v + hedge b s.neg (-x) v

/-- z is the larger normalized incidence in a single step, zero for
pairs. The fee reserves half the drift for other nonnegative costs. -/
structure Step (η b z : ℝ) (s p l r : Node I) : Prop where
  positive : Response z s.pos p.pos l.pos r.pos
  negative : Response z s.neg p.neg r.neg l.neg
  first : total s.pos ≤ 1
  second : total s.neg ≤ 1
  small : 0 ≤ z ∧ z ≤ 1/2
  heavy : 0 < z → 4*η*b ≤ z
  variance : 8*z^2 ≤ fee s.pos l.pos r.pos + fee s.neg r.neg l.neg
  drift : avg η p.extra l.extra r.extra ≤ s.extra + (fee s.pos l.pos r.pos + fee s.neg r.neg l.neg)/8

variable {S P L R : Node I}

theorem descent (h : Step η b z S P L R) (he : 0 < η) (he' : η ≤ 1/2)
    (hb : 0 ≤ b) (hb' : b ≤ 1/2) (x v : ℝ) :
    score b P x v ≤ score b S x v ∨ score b L (x-z) (v+z^2) ≤ score b S x v ∨
    score b R (x+z) (v+z^2) ≤ score b S x v := by
  have hp := (potential_drop h.positive he' h.first).1
  have hn := (potential_drop h.negative he' h.second).1
  have ha := hedged h.positive he he' hb hb' h.small.1 h.small.2 h.heavy x v
  have hc := hedged h.negative he he' hb hb' h.small.1 h.small.2 h.heavy (-x) v
  have hx := h.drift
  have hv : avg η (score b P x v) (score b L (x-z) (v+z^2)) (score b R (x+z) (v+z^2))
      ≤ score b S x v := by
    unfold score fuel
    rw [show -(x-z) = -x+z by ring,show -(x+z) = -x-z by ring]
    unfold avg at *
    linarith only [hp,hn,ha,hc,hx,h.variance,mul_nonneg he.le (sq_nonneg z)]
  by_contra! hh
  unfold avg at hv
  linarith only [hv,mul_lt_mul_of_pos_left hh.1 he,
    mul_lt_mul_of_pos_left (add_lt_add hh.2.1 hh.2.2) (show 0 < 1-η by linarith)]

end Barrier.Restrict
