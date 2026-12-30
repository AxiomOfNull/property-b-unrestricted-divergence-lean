import Barrier.OmitPrice

noncomputable section
namespace Barrier.Triples
open Finset ErdosAsymptotic.Grid Plant
open scoped Classical
variable {V I Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]
namespace Trial
variable (t : Trial V I Ω) {J : Finset I}

def omits (J : Finset I) (v : V) (l : Fin 3) (x : Ω) :=
  ∃ i ∈ J, v ∉ t.A i ∧ t.high x v ∧ t.label x l = t.L i ∧
      (t.low x (t.A i) ∨ t.low x (t.common J))

def sparsePair (J : Finset I) (l k : Fin 3) (x : Ω) :=
  ∃ v ∈ univ \ t.common J, ∃ w ∈ univ \ t.common J, v ≠ w ∧ l ≠ k ∧
    t.low x (t.common J) ∧ t.high x v ∧ t.high x w ∧
    (∃ i ∈ J, v ∈ t.A i ∧ t.label x l = t.L i) ∧
    ∃ j ∈ J, w ∈ t.A j ∧ t.label x k = t.L j

def anyMiss (J : Finset I) (x : Ω) := ∃ v ∈ t.common J, ∃ l ∈ univ, t.omits J v l x
def anyPair (J : Finset I) (x : Ω) := ∃ l ∈ univ, ∃ k ∈ univ, t.sparsePair J l k x

theorem split (ho : t.d ≤ t.c) {x : Ω} (hx : t.win J x) :
    t.anyMiss J x ∨ t.anyPair J x := by
  obtain ⟨i,y,hy,hl,h⟩ := hx
  by_cases hm : t.anyMiss J x
  · exact Or.inl hm
  right
  have hc : t.low x (t.common J) := by
    refine le_trans (card_le_card ?_) hl
    intro v hv
    obtain ⟨hv',hh⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨?_,hh⟩
    exact Classical.byContradiction fun ha =>
      hm ⟨v,hv',0,mem_univ _,i 0,(h 0).1,ha,ho.trans_lt hh,(h 0).2.1,Or.inl hl⟩
  have keep (l k) (ha : y l ∈ t.common J) : y l ∈ t.A (i k) :=
    Classical.byContradiction fun hb => hm ⟨y l,ha,k,mem_univ _,i k,(h k).1,hb,
      (h l).2.2.2.1,(h k).2.1,Or.inr hc⟩
  have uniq {l k} (hne : l ≠ k) (ha : y l ∈ t.common J) : y k ∉ t.common J :=
    fun hb => ((h k).2.2.2.2 _ (keep l k ha) (hy.ne hne)).not_ge
      ((h l).2.2.2.2 _ (keep k l hb) (hy.ne hne.symm)).le
  have pick {l k} (hne : l ≠ k) (ha : y l ∉ t.common J) (hb : y k ∉ t.common J) :
      t.anyPair J x :=
    ⟨l,mem_univ _,k,mem_univ _,y l,mem_sdiff.mpr ⟨mem_univ _,ha⟩,y k,
      mem_sdiff.mpr ⟨mem_univ _,hb⟩,hy.ne hne,hne,hc,(h l).2.2.2.1,(h k).2.2.2.1,
      ⟨i l,(h l).1,(h l).2.2.1,(h l).2.1⟩,i k,(h k).1,(h k).2.2.1,(h k).2.1⟩
  by_cases h₀ : y 0 ∈ t.common J
  · exact pick (l:=1) (k:=2) (by decide) (uniq (by decide) h₀) (uniq (by decide) h₀)
  by_cases h₁ : y 1 ∈ t.common J
  · exact pick (l:=0) (k:=2) (by decide) h₀ (uniq (by decide) h₁)
  exact pick (by decide) h₀ h₁

theorem bit_under {P Q : Prop} (h : P → Q) : bit P ≤ bit Q := by
  by_cases hp : P
  · rw [bit_pos hp,bit_pos (h hp)]
  rw [bit_neg hp];exact bit_nn _

theorem charge_one (h : t.Inputs J) (hc : t.thin (t.common J))
    {v : V} (hv : v ∈ t.common J) (l : Fin 3) :
    wt t.μ (t.omits J v l)*t.n^2 ≤ 2*t.H*t.B*t.D*t.pay J v := by
  have hn := h.base
  have hh := h.small
  have hd : 0 ≤ t.D := zero_le_one.trans h.loss
  have hb := h.mass
  have hr := h.speed v
  rw [pay,ErdosAsymptotic.Distance.omitFee,ite_eq_left (mem_filter.mp hv).2]
  by_cases hz : t.Q ≤ t.miss J v
  · rw [min_eq_left hz]
    have hu : wt t.μ (t.omits J v l) ≤ t.B*(t.D*t.r v/t.n) := by
      refine le_trans ?_ (h.upper v)
      exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (bit_under fun ⟨_,_,_,h₁,_⟩ => h₁) (h.nn x)
    refine (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans ?_
    rw [show t.B*(t.D*t.r v/t.n)*t.n^2 = t.B*t.D*t.r v*t.n by field_simp]
    linarith only [mul_le_mul_of_nonneg_left h.enough
      (by positivity : 0 ≤ t.B*t.D*t.r v),show 0 ≤ t.B*t.D*t.r v*t.n by positivity]
  rw [min_eq_right (le_of_not_ge hz),miss,mul_sum,mul_sum]
  let P (i : I) x := v ∉ t.A i ∧ t.high x v ∧ t.label x l = t.L i ∧
      (t.low x (t.A i) ∨ t.low x (t.common J))
  refine le_trans (mul_le_mul_of_nonneg_right (Triples.cover h.nn J P (fun _ ha => ha))
    (sq_nonneg _)) ?_
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  by_cases hi' : v ∈ t.A i
  · simp [P,hi',wt,bit]
  rw [ite_eq_left hi']
  have hm := either h.nn
    (fun x => t.low x (t.A i) ∧ t.high x v ∧ t.label x l = t.L i)
    (fun x => t.low x (t.common J) ∧ t.high x v ∧ t.label x l = t.L i)
    (P:=P i) (fun _ ha => ha.2.2.2.imp (fun hh => ⟨hh,ha.2.1,ha.2.2.1⟩)
      fun hh => ⟨hh,ha.2.1,ha.2.2.1⟩)
  refine (mul_le_mul_of_nonneg_right (hm.trans (add_le_add
    ((h.tail i hi).2.2.1 v l i) (hc.2.2.1 v l i))) (sq_nonneg _)).trans_eq ?_
  field_simp
  <;> ring

end Trial
end Barrier.Triples
