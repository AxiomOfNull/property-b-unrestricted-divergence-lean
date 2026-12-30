module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Assignment optimization on an integer time grid. Each used point buys
a single budget covering every assigned row. The minimum is over all
budget vectors and ties are unrestricted. Price units are 16 times the
length of one step plus the actual delay in ticks.
-/
namespace ErdosAsymptotic.Exchange
open Finset
variable {ι α : Type*} [Fintype α] [DecidableEq α]

def Feasible (ok : ι → α → Prop) (price : ι → α → ℕ) (cost : α → ℕ) : Prop :=
  ∀ i, ∃ x, ok i x ∧ price i x ≤ cost x

structure Optimal (ok : ι → α → Prop) (price : ι → α → ℕ)
    (cost : α → ℕ) (f : ι → α) : Prop where
  valid : ∀ i, ok i (f i)
  paid : ∀ i, price i (f i) ≤ cost (f i)
  least : ∀ d, Feasible ok price d → ∑ x, cost x ≤ ∑ x, d x

omit [DecidableEq α] in
theorem exists_optimal (ok : ι → α → Prop) (price : ι → α → ℕ)
    {M : ℕ} (h : ∀ i, ∃ x, ok i x ∧ price i x ≤ M) :
    ∃ cost f, Optimal ok price cost f := by
  classical
  let P := fun n : ℕ => ∃ d : α → ℕ, Feasible ok price d ∧ ∑ x, d x = n
  have hex : ∃ n, P n := ⟨_, fun _ => M, h, rfl⟩
  obtain ⟨d, hd, hn⟩ := Nat.find_spec hex
  unfold Feasible at hd
  choose f hf hg using hd
  refine ⟨d, f, hf, hg, ?_⟩
  intro d' h'
  rw [hn]
  exact Nat.find_min' hex ⟨d', h', rfl⟩

variable {ok : ι → α → Prop} {price : ι → α → ℕ} {cost : α → ℕ} {f : ι → α}

/-- Pay a common residual cap on a set of sources and supplement the
destinations once each. There is no disjointness or uniqueness premise. -/
theorem exchange (h : Optimal ok price cost f) (G D : Finset α) (a b : ℕ)
    (move : ∀ i, f i ∈ G → price i (f i) ≤ a ∨ ∃ y ∈ D, ok i y ∧ price i y ≤ b) :
    ∑ x ∈ G, cost x ≤ G.card * a + D.card * b := by
  let d := fun x => (if x ∈ G then a else cost x) + (if x ∈ D then b else 0)
  have hd : Feasible ok price d := by
    intro i
    by_cases hi : f i ∈ G
    · rcases move i hi with hl | ⟨y,hy,ho,hp⟩
      · exact ⟨f i, h.valid i, by unfold d; rw [ite_eq_left hi]; omega⟩
      · exact ⟨y,ho,by unfold d; rw [ite_eq_left hy]; omega⟩
    · exact ⟨f i,h.valid i, by
        unfold d
        rw [ite_eq_right hi]
        exact (h.paid i).trans (Nat.le_add_right _ _)⟩
  have eq : (∑ x, d x) + (∑ x ∈ G, cost x) =
      (∑ x, cost x) + (G.card * a + D.card * b) := by
    have filter (S : Finset α) (g : α → ℕ) :
        (∑ x, if x ∈ S then g x else 0) = ∑ x ∈ S, g x := by
      rw [← sum_filter]
      simp
    have ha : (∑ x, if x ∈ G then a else 0) = G.card * a := by
      simp only [filter G (fun _ => a), sum_const, nsmul_eq_mul, Nat.cast_id]
    have hb : (∑ x, if x ∈ D then b else 0) = D.card * b := by
      simp only [filter D (fun _ => b), sum_const, nsmul_eq_mul, Nat.cast_id]
    rw [← filter G cost, ← ha, ← hb, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    unfold d
    by_cases hx : x ∈ G <;> simp [hx, Nat.add_comm, Nat.add_left_comm]
  have := h.least d hd
  omega

theorem used_has_row (h : Optimal ok price cost f) (x : α) (hx : 0 < cost x) :
    ∃ i, f i = x := by
  by_contra hno
  have hh := exchange h {x} ∅ 0 0 (fun i hi =>
    False.elim (hno ⟨i, mem_singleton.mp hi⟩))
  simp at hh
  omega

def priceAt (step : ℕ) (time : α → ℕ) (finish : ι → ℕ) (i : ι) (x : α) : ℕ :=
  16 * step + (finish i - time x)

variable {step : ℕ} {time : α → ℕ} {finish : ι → ℕ}

/-- Every late completion is close in terms of the number of distinct
late destinations. In particular the number of rows is irrelevant. -/
theorem late_deadline (h : Optimal ok (priceAt step time finish) cost f)
    (last : ι → α) (ho : ∀ i, ok i (last i)) (ht : ∀ i, time (last i) = finish i)
    (x : α) (u : ℕ) (hu : time x ≤ u) (D : Finset α)
    (hc : ∀ i, f i = x → u < finish i → last i ∈ D)
    (i : ι) (hi : f i = x) :
    finish i ≤ u + 16 * step * D.card := by
  have he := exchange h {x} D (16*step + (u - time x)) (16*step) (by
    intro j hj
    have hj' := mem_singleton.mp hj
    by_cases hl : u < finish j
    · right
      exact ⟨last j,hc j hj' hl,ho j,by simp [priceAt, ht]⟩
    · left
      simp only [priceAt, hj']
      omega)
  rw [sum_singleton, card_singleton, one_mul, Nat.mul_comm D.card] at he
  have hi' := h.paid i
  rw [hi,priceAt] at hi'
  omega

/-- A prescribed partial matching never blocks every remaining assignment.
The alternate point y i will be the latest outside trace point of row i. -/
theorem extend (h : Optimal ok (priceAt step time finish) cost f)
    (hs : 0 < step) (j : ℕ) (hj : 10 ≤ j) (H : Finset α)
    (hH : j ≤ H.card) (used : ∀ x ∈ H, 0 < cost x)
    (y : ι → α) (alt : ∀ i, f i ∈ H → ok i (y i) ∧ finish i ≤ time (y i) + 2*j*step)
    (L D : Finset α) (hl : L.card ≤ 2) (hd : D.card ≤ 2) :
    ∃ i, f i ∈ H ∧ f i ∉ L ∧ y i ∉ D := by
  by_contra hn
  have hx := exchange h (H \ L) D 0 (16*step + 2*j*step) (by
    intro i hi
    obtain ⟨hh,hl'⟩ := mem_sdiff.mp hi
    have hy : y i ∈ D := by
      by_contra hy'
      exact hn ⟨i,hh,hl',hy'⟩
    obtain ⟨ho,ht⟩ := alt i hh
    right
    exact ⟨y i, hy, ho, by unfold priceAt; omega⟩)
  have lower : (H \ L).card * (16 * step) ≤ ∑ x ∈ H \ L, cost x := by
    have hc : (H \ L).card * (16 * step) = ∑ _x ∈ H \ L, 16 * step := by
      simp [nsmul_eq_mul]
    rw [hc]
    refine sum_le_sum fun x hmem => ?_
    obtain ⟨i, hi⟩ := used_has_row h x (used x (mem_sdiff.mp hmem).1)
    have hpi := h.paid i
    rw [hi, priceAt] at hpi
    omega
  have hcount := card_le_card_sdiff_add_card (s := H) (t := L)
  have hwide : j ≤ (H \ L).card + 2 := by omega
  have hlower := Nat.mul_le_mul_right (16 * step) hwide
  have hupper := Nat.mul_le_mul_right (16 * step + 2*j*step) hd
  have hj' := Nat.mul_le_mul_right step hj
  nlinarith

theorem triple (h : Optimal ok (priceAt step time finish) cost f)
    (hs : 0 < step) (j : ℕ) (hj : 10 ≤ j) (H : Finset α)
    (hH : j ≤ H.card) (used : ∀ x ∈ H, 0 < cost x)
    (y : ι → α) (alt : ∀ i, f i ∈ H → ok i (y i) ∧ finish i ≤ time (y i) + 2*j*step)
    (a : ι) (ha : f a ∈ H) :
    ∃ b c, f a ∈ H ∧ f b ∈ H ∧ f c ∈ H ∧
      f b ≠ f a ∧ f c ≠ f a ∧ f c ≠ f b ∧
      y b ≠ y a ∧ y c ≠ y a ∧ y c ≠ y b := by
  obtain ⟨b,hb,hbf,hby⟩ := extend h hs j hj H hH used y alt {f a} {y a}
    (by simp) (by simp)
  have two (x z : α) : ( {x,z} : Finset α).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  obtain ⟨c,hc,hcf,hcy⟩ := extend h hs j hj H hH used y alt {f a, f b} {y a, y b}
    (two _ _) (two _ _)
  simp only [mem_insert, mem_singleton, not_or] at hbf hby hcf hcy
  exact ⟨b,c,ha,hb,hc,hbf,hcf.1,hcf.2,hby,hcy.1,hcy.2⟩

end ErdosAsymptotic.Exchange
