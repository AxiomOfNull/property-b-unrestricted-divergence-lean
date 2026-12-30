import Barrier.Stage


noncomputable section
namespace Barrier.Arena
open Finset ErdosAsymptotic.Exchange ErdosAsymptotic.Colour
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

open Rows
open scoped Classical
variable {D L : ℕ} [NeZero D] {A : Arena V I} {c : Bool} {b : I} {s j : ℕ}
    {P : I → Prop} {x : V → Fin D} {M : System V (Fin D) I}
    {a v : V}

open ErdosAsymptotic.Grid

namespace Stage
variable (B : Stage V I) (M)

theorem convert_hit {α n : ℝ} {r : V → ℕ} (ha : 0 < α) (hn : 0 < n)
    {row : I → Prop} {C : Prop} (hf : B.Covers M row C)
    {k} (hk : k ∈ B.stops) (h : B.hit M L k x) :
    B.localLoss M r α n x ∨ B.badTest M L (Sign.readout L M.time x) ∨
      B.supplied M r α n row C x := by
  obtain ⟨A,c,b,he,ht,hr,hF,hg,hc,hm,hw⟩ := h
  have hm' : minAt M (A.edge b) (B.start k+1) x := hF.symm ▸ hm
  by_cases hl : B.tooMuch M r α n
  · left
    refine ⟨k,hk,?_⟩
    rw [localFrame,localSystem,if_pos hl,if_pos hl,← hF,← hg]
    exact ordinary_region hw.1 he.symm ht.symm hr.subset hm'
  rcases hw.2 B.allow with hh|hh
  · by_cases ho : Opportunity (B.kept M) B.F r (B.start k+1+B.j*B.g) B.g x ≤ 48*α*n
    · left
      refine ⟨k,hk,?_⟩
      rw [localFrame,localSystem,if_neg hl,if_neg hl]
      refine fourth_region (M:=B.kept M) hm ?_ ho
      rw [← hF,← hg]
      exact packed hh he.symm ht.symm (fun i hi hp =>
        (in_restrict M).mpr ⟨hr ▸ hi,hp⟩)
    exact Or.inr (Or.inr (B.high M ha hn hf hk hm hl ho))
  right;left
  refine ⟨k,hk,A,c,b,(fun i => ¬B.allow i),he,hF,hg,hc,?_,?_,?_,hh⟩
  · exact fun i hi hp => (in_restrict M).mpr ⟨hr ▸ hi,hp⟩
  · intro v;rw [ht];rfl
  rw [ht];exact hm

theorem high_hit {k} (hk : k ∈ B.stops) (h : B.hit M L k x)
    (hj : 100 < B.j) (r : V → ℕ) :
    ∃ first, ∃ i ∈ B.stops,
      (prescribedFrame (B.start i) B.j B.g first).event M B.F r x := by
  obtain ⟨A,c,b,he,ht,hr,hF,hg,_,hm,hw⟩ := h
  obtain ⟨a,ha⟩ := prescribed_region (r:=r) hw.1 he.symm ht.symm hr.subset (hF.symm ▸ hm) hj
  exact ⟨a,k,hk,by rw [← hF,← hg];exact ha⟩

end Stage
end Barrier.Arena
