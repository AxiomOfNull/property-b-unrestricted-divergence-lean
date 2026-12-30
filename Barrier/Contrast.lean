import Barrier.TripleData

noncomputable section
namespace Barrier.Triples
open Finset ErdosAsymptotic.Grid Plant
open scoped Classical
variable {V I Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]
namespace Trial
variable (t : Trial V I Ω) {J : Finset I}

def diff (i j : I) (x : Ω) :=
  t.low x (t.A i) ∧ t.trace x (t.A i) ≠ t.trace x (t.A j)

def dist₂ (i j : I) := dist t.A t.r (t.A i) j + dist t.A t.r (t.A j) i

def bill (J : Finset I) := ∑ i ∈ J, ∑ j ∈ J, t.a i * t.a j * t.dist₂ i j

theorem contrast (h : t.Bounds) (i j : I) (P : Ω → Prop) (b : ℝ)
    (hc : ∀ v, wt t.μ (fun x => t.low x (t.A i) ∧ t.high x v ∧ P x) ≤ b*t.r v) :
    wt t.μ (fun x => t.diff i j x ∧ P x) ≤ b*t.dist₂ i j := by
  let E := fun (U : Finset V) x => ∃ v ∈ U, t.low x (t.A i) ∧ t.high x v ∧ P x
  have cost (U : Finset V) : wt t.μ (E U) ≤ b * ∑ v ∈ U, t.r v := by
    rw [mul_sum]
    exact (Triples.cover h.nn U (fun v x => t.low x (t.A i) ∧ t.high x v ∧ P x)
      (fun _ hh => hh)).trans (sum_le_sum (fun v _ => hc v))
  unfold dist₂ Plant.dist
  rw [mul_add]
  refine le_trans (either h.nn (E (t.A j \ t.A i)) (E (t.A i \ t.A j)) ?_)
    (add_le_add (cost _) (cost _))
  rintro x ⟨⟨hl,hd⟩,hp⟩
  by_contra! hn
  apply hd
  ext v
  simp only [trace,mem_filter]
  constructor
  · exact fun ⟨hv,hh⟩ => ⟨Classical.byContradiction fun hno =>
      hn.2 ⟨v,mem_sdiff.mpr ⟨hv,hno⟩,hl,hh,hp⟩,hh⟩
  exact fun ⟨hv,hh⟩ => ⟨Classical.byContradiction fun hno =>
    hn.1 ⟨v,mem_sdiff.mpr ⟨hv,hno⟩,hl,hh,hp⟩,hh⟩

theorem win_diff {x : Ω} (h : t.win J x) :
    ∃ i ∈ J, ∃ j ∈ J, t.diff i j x ∧ t.label x 0 = t.L i ∧ t.label x 1 = t.L j := by
  obtain ⟨i,y,hi,hl,hh⟩ := h
  obtain ⟨hm,he,hv,h₀,ht⟩ := hh 0
  obtain ⟨hm',he',hv',h₁,ht'⟩ := hh 1
  refine ⟨_,hm,_,hm',⟨hl,?_⟩,he,he'⟩
  intro heq
  have hne := hi.ne (by decide : (0:Fin 3) ≠ 1)
  have hu : y 0 ∈ t.trace x (t.A (i 1)) := heq ▸
    (show y 0 ∈ t.trace x (t.A (i 0)) from mem_filter.mpr ⟨hv,h₀⟩)
  have hw : y 1 ∈ t.trace x (t.A (i 0)) := heq.symm ▸
    (show y 1 ∈ t.trace x (t.A (i 1)) from mem_filter.mpr ⟨hv',h₁⟩)
  exact (ht _ (mem_filter.mp hw).1 hne.symm).not_ge (ht' _ (mem_filter.mp hu).1 hne).le

theorem vs_reference (ho : t.d ≤ t.c) (z : I) {x : Ω} (h : t.win J x) :
    ∃ i ∈ J, (t.diff i z x ∧ t.label x 0 = t.L i) ∨
      (t.diff z i x ∧ t.label x 1 = t.L i) := by
  obtain ⟨i,hi,j,hj,⟨hl,hd⟩,ha,hb⟩ := t.win_diff h
  by_cases he : t.trace x (t.A i) = t.trace x (t.A z)
  · have heq (P : Finset V) : P.filter (fun v => t.c < t.time x v) =
        (t.trace x P).filter (fun v => t.c < t.time x v) := by
      ext v
      simp only [mem_filter,trace,high]
      exact ⟨fun hv => ⟨⟨hv.1,ho.trans_lt hv.2⟩,hv.2⟩,fun hv => ⟨hv.1.1,hv.2⟩⟩
    unfold low at hl
    rw [heq,he,← heq] at hl
    exact ⟨j,hj,Or.inr ⟨⟨hl,he ▸ hd⟩,hb⟩⟩
  exact ⟨i,hi,Or.inl ⟨⟨hl,he⟩,ha⟩⟩

end Trial
end Barrier.Triples
