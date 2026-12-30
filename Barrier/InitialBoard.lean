import Barrier.PairTree

noncomputable section
namespace Barrier.Restrict
open Real Finset ErdosAsymptotic.Grid
variable {V I : Type} [DecidableEq V] [Fintype I]

namespace Board
open ErdosAsymptotic
variable [Fintype V] {n : ℕ} {q : Rates} {H : Finset (Finset V)}

def start (H : Finset (Finset V)) : Board V (↥H) where
  fresh := univ
  edge := Subtype.val
  live _ _ := True
  one _ := 0
  two _ := 0

theorem initial_bad (hn : ¬PropertyB H) : (start H).bad := by
  intro f
  by_contra h
  refine hn ⟨fun v => if f v then 1 else 0,?_⟩
  intro e he j
  by_contra ha
  have hb (v : V) (hv : v ∈ e) : (if f v then 1 else 0 : Fin 2) ≠ j :=
    fun hj => ha ⟨v,hv,hj⟩
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · refine h ⟨true,⟨e,he⟩,trivial,fun v hv => ?_⟩
    have := hb v hv
    cases h' : f v <;> simp_all
  refine h ⟨false,⟨e,he⟩,trivial,fun v hv => ?_⟩
  have := hb v hv
  cases h' : f v <;> simp_all

theorem initial_total (hu : Uniform n H) (z : ℝ) (c : Bool) :
    total ((start H).side z c) = (H.card:ℝ) * (z^2 * (1/2:ℝ)^n) := by
  have hw (i : ↥H) : ((start H).side z c).w i = z^2*(1/2:ℝ)^n := by
    simp [side,start,bit,hu i.val i.property]
  simp [total,hw,nsmul_eq_mul]

theorem initial (hu : Uniform n H) (hn : ¬PropertyB H) (hq : q.n = n)
    (hsize : (H.card:ℝ) * (q.z^2 * (1/2:ℝ)^n) ≤ 1/40) :
    ∃ S : Position q V (↥H), (node q S).extra ≤ 1/4 ∧
      total (node q S).pos + total (node q S).neg ≤ 1/20 ∧
      (∀ i, (node q S).pos.marks i = 0) ∧ (∀ i, (node q S).neg.marks i = 0) := by
  have hok : (start H).Sound q.n := by
    refine ⟨initial_bad hn,fun i => ?_,fun _ => le_rfl,fun _ => le_rfl,fun i => ?_⟩
    · simp [start,hq,hu i.val i.property]
    simp [start,sdiff_eq_empty_iff_subset.mpr (subset_univ i.val)]
  have ht (c : Bool) : total ((start H).side q.z c) ≤ 1/40 :=
    (initial_total hu _ c).trans_le hsize
  let S : Position q V (↥H) := ⟨start H,hok,fun c => (ht c).trans (by norm_num)⟩
  refine ⟨S,?_,?_,fun _ => rfl,fun _ => rfl⟩
  · have he (i : ↥H) : (start H).toll q i = 2 := by
      simp [toll,power,width,used,start,hq,hu i.val i.property]
      <;> norm_num
    have hb (c : Bool) : (start H).bill q c = total ((start H).side q.z c) * 2 := by
      simp only [bill,total,he,sum_mul]
    have hm : (start H).penalty q = 0 := by simp [penalty,bit,mark,start]
    change (start H).penalty q/(64*q.θ) + (start H).bill q true + (start H).bill q false ≤ _
    rw [hb,hb,hm,zero_div]
    linarith only [ht true,ht false]
  change total ((start H).side q.z true) + total ((start H).side q.z false) ≤ _
  linarith only [ht true,ht false]

end Board
end Barrier.Restrict
