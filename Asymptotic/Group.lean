module
public import Asymptotic.Marks

@[expose] public section
noncomputable section
namespace ErdosAsymptotic.Late
open Finset Grid

variable {β : Type*} [Fintype β] [DecidableEq β] {n s p q : ℕ}

/-- A specified label is the unique first arrival at time s. -/
def firstAt (x : β) (s : ℕ) (t : β → Fin n) : Prop :=
  tick (t x) = s ∧ ∀ y ∈ univ.erase x, s < tick (t y)

/-- Labels with arrival time in the half-open interval (s,p]. -/
def band (s p : ℕ) (t : β → Fin n) :=
  univ.filter fun y => s < tick (t y) ∧ tick (t y) ≤ p

def tickWeight (s p q : ℕ) (a b : ℝ) (w : Fin n) : ℝ :=
  bit (s < tick w) * (if s < tick w ∧ tick w ≤ p then a else 1) *
    (if p < tick w ∧ tick w ≤ q then b else 1)

theorem E_tick_eq (hs : 0 < s) (hsn : s ≤ n) :
    E (fun w : Fin n => bit (tick w = s)) = 1 / (n : ℝ) := by
  have h (w : Fin n) : bit (tick w = s) =
      bit (tick w ≤ s) - bit (tick w ≤ s-1) := by
    unfold bit
    split_ifs <;> norm_num <;> omega
  simp_rw [h]
  rw [E_sub, tick_cdf, tick_cdf, min_eq_left hsn, min_eq_left (by omega),
    Nat.cast_sub hs, Nat.cast_one]
  ring

theorem E_tickWeight (a b : ℝ) (hsp : s ≤ p) (hpq : p ≤ q) (hq : q ≤ n) :
    E (tickWeight s p q a b : Fin n → ℝ) =
      (((p : ℝ)-s)*a + ((q : ℝ)-p)*b + ((n : ℝ)-q)) / n := by
  have h (w : Fin n) : tickWeight s p q a b w =
      (bit (tick w ≤ p) - bit (tick w ≤ s)) * a +
      (bit (tick w ≤ q) - bit (tick w ≤ p)) * b +
      (bit (tick w ≤ n) - bit (tick w ≤ q)) := by
    have hn : tick w ≤ n := w.isLt
    rcases le_or_gt (tick w) s with h | h
    · simp [tickWeight, bit, h, h.trans hsp, h.trans (hsp.trans hpq), hn,
        Nat.not_lt.mpr h]
    rcases le_or_gt (tick w) p with h' | h'
    · simp [tickWeight, bit, h, h', h'.trans hpq, hn, h.not_ge, Nat.not_lt.mpr h']
    rcases le_or_gt (tick w) q with h'' | h''
    · simp [tickWeight, bit, h, h', h'', hn, h.not_ge, h'.not_ge]
    · simp [tickWeight, bit, h, h', hn, h.not_ge, h'.not_ge, h''.not_ge]
  change E (fun w : Fin n => tickWeight s p q a b w) = _
  simp_rw [h]
  rw [E_add, E_add, E_right, E_right, E_sub, E_sub, E_sub]
  simp only [tick_cdf, min_eq_left (hsp.trans (hpq.trans hq)),
    min_eq_left (hpq.trans hq), min_eq_left hq, min_self]
  ring

theorem tickWeight_prod (x : β) (a b : ℝ) (hsp : s ≤ p) (t : β → Fin n) :
    bit (firstAt x s t) * a ^ (band s p t).card * b ^ (band p q t).card =
      bit (tick (t x) = s) * ∏ y ∈ univ.erase x, tickWeight s p q a b (t y) := by
  by_cases h : tick (t x) = s
  · have he (r u : ℕ) (hr : s ≤ r) :
        (univ.erase x).filter (fun y => r < tick (t y) ∧ tick (t y) ≤ u) = band r u t := by
      ext y
      by_cases e : y = x
      · simp [band, e, h, Nat.not_lt.mpr hr]
      · simp [band, e]
    have hb : bit (firstAt x s t) = bit (∀ y ∈ univ.erase x, s < tick (t y)) := by
      simp [firstAt, h]
    simp only [tickWeight, prod_mul_distrib, ← prod_filter, prod_const,
      he s p le_rfl, he p q hsp, hb, bit_all, bit_pos h, one_mul]
  · rw [bit_neg (show ¬firstAt x s t from fun e => h e.1), bit_neg h]
    simp

/-- Product law with a separate payoff for one designated label. -/
theorem E_distinguished {Ω : Type*} [Fintype Ω] (x : β) (f g : Ω → ℝ) :
    E (fun t : β → Ω => f (t x) * ∏ y ∈ univ.erase x, g (t y)) =
      E f * E g ^ (Fintype.card β - 1) := by
  let F (y : β) := if y = x then f else g
  have hp (H : (Ω → ℝ) → β → ℝ) :
      (∏ y, H (F y) y) = H f x * ∏ y ∈ univ.erase x, H g y := by
    rw [← mul_prod_erase _ _ (mem_univ x)]
    congr 1
    · simp [F]
    · exact prod_congr rfl fun y hy => by simp [F, (mem_erase.mp hy).1]
  have h := E_prod F
  have ht (t : β → Ω) := hp (fun f y => f (t y))
  simp only [ht, hp (fun f _ => E f), prod_const, card_erase_of_mem (mem_univ x),
    card_univ] at h
  exact h

/-- Joint generating function for two groups after a fixed strict minimum. -/
theorem group_moment (x : β) (a b : ℝ) (hs : 0 < s)
    (hsp : s ≤ p) (hpq : p ≤ q) (hq : q ≤ n) :
    E (fun t : β → Fin n => bit (firstAt x s t) * a ^ (band s p t).card *
      b ^ (band p q t).card) =
      1 / (n : ℝ) * ((((p : ℝ)-s)*a + ((q : ℝ)-p)*b + ((n : ℝ)-q))/n) ^
        (Fintype.card β - 1) := by
  simp_rw [tickWeight_prod x a b hsp]
  rw [E_distinguished x (fun w => bit (tick w = s)) (tickWeight s p q a b),
    E_tick_eq hs (hsp.trans (hpq.trans hq)), E_tickWeight a b hsp hpq hq]

end ErdosAsymptotic.Late
