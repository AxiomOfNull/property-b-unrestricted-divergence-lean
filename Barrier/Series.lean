import Barrier.Binomial
import Barrier.ProductBound

noncomputable section
namespace Barrier.Series
open Finset Binomial
variable {V Y : Type} [DecidableEq V] [Fintype V] [Fintype Y]

abbrev Trial (Y V : Type) [Fintype Y] [Fintype V] := Law (Y × Finset V)
abbrev Weight (Y V : Type) := Y → Finset V → ℝ

def bounded (f : Weight Y V) (B : ℝ) := ∀ y s, |f y s| ≤ B
def localSum (k : ℕ) (f : Weight Y V) (z : Y × Finset V) :=
  ∑ A ∈ z.2.powersetCard k, f z.1 A
def value (k : ℕ) (t : ℝ) (f : Weight Y V) (z : Y × Finset V) :=
  t^(z.2.card-k) * localSum k f z
def lift (k j : ℕ) (f : Weight Y V) (y : Y) (s : Finset V) :=
  if s.card = k+j then localSum k f (y,s) else 0

variable (σ : Trial Y V) (k : ℕ) (t h : ℝ) (f : Weight Y V)
def coeff := σ.avg (value k t f)
def moment := σ.avg fun z => (z.2.card.choose k : ℝ)

omit [Fintype V] [Fintype Y] [DecidableEq V] in
theorem boundLocal {B : ℝ} (hf : bounded f B) (z : Y × Finset V) :
    |localSum k f z| ≤ (z.2.card.choose k : ℝ)*B := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ B (fun A _ => hf z.1 A)).trans_eq ?_
  rw [card_powersetCard,nsmul_eq_mul]

omit [Fintype V] [Fintype Y] [DecidableEq V] in
theorem boundLift (j) {B : ℝ} (hB : 0 ≤ B) (hf : bounded f B) :
    bounded (lift k j f) ((2:ℝ)^(k+j)*B) := by
  intro y s
  unfold lift
  split
  · rename_i he
    refine (boundLocal k f hf (y,s)).trans (mul_le_mul_of_nonneg_right ?_ hB)
    change (s.card.choose k : ℝ) ≤ _
    rw [he]
    exact_mod_cast Nat.choose_le_two_pow (k+j) k
  · rw [abs_zero]; positivity

omit [Fintype V] [Fintype Y] in
theorem lift_id (j) (z : Y × Finset V) :
    localSum (k+j) (lift k j f) z = ((z.2.card-k).choose j:ℝ) * localSum k f z := by
  refine Eq.trans (sum_congr rfl fun s hs => ite_eq_left (mem_powersetCard.mp hs).2) ?_
  exact nest z.2 k j (f z.1)

omit [Fintype V] [Fintype Y] in
theorem expansion (d) (z : Y × Finset V) :
    ∑ j ∈ range d, (-h)^j * value (k+j) t (lift k j f) z =
      poly (z.2.card-k) d t h * localSum k f z := by
  rw [poly,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [value,lift_id,← Nat.sub_sub]
  ring

omit [Fintype V] [Fintype Y] in
theorem multiplicity (j) (z : Y × Finset V) :
    ((z.2.card-k).choose j:ℝ) * z.2.card.choose k ≤
    (z.2.card.choose (k+j):ℝ) * 2^(k+j) := by
  have h := lift_id k (fun (_ : Y) (_ : Finset V) => (1:ℝ)) j z
  have he : localSum k (fun (_ : Y) (_ : Finset V) => (1:ℝ)) z = z.2.card.choose k := by
    simp [localSum,card_powersetCard]
  rw [he] at h
  have hh := boundLift k (fun (_ : Y) (_ : Finset V) => (1:ℝ)) j zero_le_one
    (fun _ _ => by norm_num)
  rw [mul_one] at hh
  rw [← h]
  exact (le_abs_self _).trans (boundLocal _ _ hh z)

omit [DecidableEq V] in
theorem abs_avg {T : Type} [Fintype T] (μ : Law T) (u : T → ℝ) :
    |μ.avg u| ≤ μ.avg (fun x => |u x|) := by
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ => ?_)
  rw [abs_mul,abs_of_nonneg (μ.nn x)]

theorem remainder {B : ℝ} (d : ℕ) (hh : 0 ≤ h) (ht : h ≤ t) (hu : t ≤ 1)
    (hB : 0 ≤ B) (hf : bounded f B) :
    |coeff σ k (t-h) f - ∑ j ∈ range d, (-h)^j * coeff σ (k+j) t (lift k j f)| ≤
      h^d * 2^(k+d) * B * moment σ (k+d) := by
  unfold coeff moment
  simp_rw [← Law.mul]
  rw [← Law.sum σ (range d) (fun z j => (-h)^j * value (k+j) t (lift k j f) z),← Law.sub]
  refine (abs_avg _ _).trans (σ.mono fun z => ?_)
  rw [expansion,value,← sub_mul,abs_mul]
  refine (mul_le_mul (taylor _ d hh ht hu) (boundLocal _ _ hf _) (abs_nonneg _) (by positivity)).trans ?_
  have he := mul_le_mul_of_nonneg_left (multiplicity k d z) (show 0 ≤ h^d*B by positivity)
  convert he using 1 <;> ring

end Barrier.Series
