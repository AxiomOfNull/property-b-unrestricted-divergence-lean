import Barrier.Single
import Barrier.Scatter

noncomputable section
namespace Barrier
open Finset ErdosAsymptotic.Grid
variable {V U ι : Type*} [Fintype V] [DecidableEq V] [Fintype U] [Nonempty U]

/-- All possible long certificates. The common choice, including its sizes,
is permitted to depend on the entire future x. -/
def Adaptive (Z : ι → Finset V) (L : ℕ → V → U → Prop) (x : V → U) :=
  ∃ (A : ι → Finset V) (rep : ι → V), Function.Injective rep ∧
    (∀ i, rep i ∈ A i) ∧ (∀ i, A i ⊆ Z i) ∧ ∀ i, ∀ v ∈ A i, L (A i).card v (x v)

/-- Ordinary short hits on just the retained slots. -/
def Quick (Z : ι → Finset V) (Y : V → U → Prop) (keep : ι → Prop) (x : V → U) :=
  ∃ rep : Subtype keep → V, Function.Injective rep ∧
    ∀ i, rep i ∈ Z i.val ∧ Y (rep i) (x (rep i))

def price (R : V → U → Prop) (Z : Finset V) (Y : V → U → Prop) :=
  min 1 (∑ v ∈ Z, probAt R v (Y v))

theorem hit_upper (R : V → U → Prop) (Z : Finset V) (Y : V → U → Prop) :
    joint R (Hit Z Y) ≤ price R Z Y * pr (box R) := by
  have h : joint R (Hit Z Y) ≤ ∑ v ∈ Z, pr (fun x => box R x ∧ Y v (x v)) := by
    apply union_bound (Q := fun v x => box R x ∧ Y v (x v))
    rintro x ⟨hx,v,hv,h⟩
    exact ⟨v,hv,hx,h⟩
  have hu : joint R (Hit Z Y) ≤ (∑ v ∈ Z, probAt R v (Y v)) * pr (box R) := by
    rw [mul_comm,mul_sum]
    refine h.trans (sum_le_sum fun v _ => ?_)
    simpa using (box_inter R Y {v}).le
  unfold price
  rcases le_total 1 (∑ v ∈ Z, probAt R v (Y v)) with hh|hh
  · rw [min_eq_left hh,one_mul]
    exact joint_le _ _
  · rw [min_eq_right hh]; exact hu

omit [Fintype V] [DecidableEq V] [Fintype U] [Nonempty U] in
theorem burst_reads (Z : Finset V) (L : ℕ → V → U → Prop) :
    Reads (fun v => v ∈ Z) (Burst Z L) := by
  intro x y he
  refine exists_congr fun A => and_congr_right fun ha => and_congr_right fun _ => ?_
  refine forall_congr' fun v => forall_congr' fun hv => ?_
  rw [he v (ha hv)]

omit [Fintype V] [DecidableEq V] [Fintype U] [Nonempty U] in
theorem hit_reads (Z : Finset V) (Y : V → U → Prop) :
    Reads (fun v => v ∈ Z) (Hit Z Y) := by
  intro x y he
  exact exists_congr fun v => and_congr_right fun hv => by rw [he v hv]

omit [Fintype V] [DecidableEq V] [Fintype U] [Nonempty U] in
theorem short_project {D Z : ι → Finset V} (hd : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hs : ∀ i, D i ⊆ Z i) (Y : V → U → Prop) (keep : ι → Prop) (x : V → U)
    (h : ∀ i, keep i → Hit (D i) Y x) : Quick Z Y keep x := by
  have hh (i : Subtype keep) := h i.val i.property
  unfold Hit at hh
  choose rep hr hp using hh
  refine ⟨rep,?_,fun i => ⟨hs i (hr i),hp i⟩⟩
  intro i j he
  by_contra hn
  exact disjoint_left.mp (hd (fun h => hn (Subtype.ext h))) (hr i) (he.symm ▸ hr j)

variable [Fintype ι] [DecidableEq ι]

def KeptFee (R : V → U → Prop) (Z : ι → Finset V) (Y : V → U → Prop)
    (keep : ι → Prop) [DecidablePred keep] (i : ι) :=
  if keep i then 1 else price R (Z i) Y

theorem fixed_buckets (R : V → U → Prop) (Z D : ι → Finset V)
    (hd : Pairwise (fun i j => Disjoint (D i) (D j))) (hs : ∀ i, D i ⊆ Z i)
    (L : ℕ → V → U → Prop) (Y : V → U → Prop) (keep : ι → Prop) [DecidablePred keep]
    (c : ℝ) (hc : 1 ≤ c)
    (cap : ∀ i (k : ℕ), 0 < k → ∀ v ∈ Z i, probAt R v (L k v) ≤ c*k*probAt R v (Y v)) :
    joint R (fun x => ∀ i, Burst (D i) L x) ≤
      (12*c)^Fintype.card ι * (∏ i, KeptFee R Z Y keep i) * joint R (Quick Z Y keep) := by
  let P i := Burst (D i) L
  let Q i x := keep i → Hit (D i) Y x
  let d i := 12*c*KeptFee R Z Y keep i
  have hc' : 0 ≤ c := by linarith
  have hn (i) : 0 ≤ d i := by
    unfold d KeptFee
    split
    · positivity
    · exact mul_nonneg (by positivity) (le_min zero_le_one
        (sum_nonneg fun _ _ => (prob_bounds _ _ _).1))
  have hu (i) : joint R (P i) ≤ d i * joint R (Q i) := by
    have h₀ := slot_bound R (D i) L Y c hc (fun k hk v hv => cap i k hk v (hs i hv))
    by_cases h : keep i
    · simpa [P,d,KeptFee,h,Q] using h₀
    have ht : joint R (Hit (D i) Y) ≤ joint R (Hit (Z i) Y) := by
      refine joint_mono ?_
      rintro x _ ⟨v,hv,he⟩
      exact ⟨v,hs i hv,he⟩
    refine h₀.trans ((mul_le_mul_of_nonneg_left (ht.trans (hit_upper R (Z i) Y))
      (by positivity : 0 ≤ 12*c)).trans ?_)
    simp [d,KeptFee,h,joint,Q,mul_assoc]
  have hQ : ∀ i, Reads (fun v => v ∈ D i) (Q i) :=
    fun i x y h => imp_congr_right fun _ => hit_reads (D i) Y x y h
  have hc₁ := block_comparison R hd (P := P) (fun i => burst_reads _ _) hQ d hn hu univ
  have hq : joint R (fun x => ∀ j ∈ univ, Q j x) ≤ joint R (Quick Z Y keep) :=
    joint_mono fun x _ h => short_project hd hs Y keep x fun i => h i (mem_univ i)
  have hfin := hc₁.trans (mul_le_mul_of_nonneg_left hq (prod_nonneg (fun i _ => hn i)))
  simpa only [P,mem_univ,forall_true_left,d,prod_mul_distrib,prod_const,card_univ,mul_pow] using hfin

end Barrier
