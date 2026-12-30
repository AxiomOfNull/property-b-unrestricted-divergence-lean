import Barrier.Twins

noncomputable section
namespace Barrier.ShortCut
open Finset ErdosAsymptotic.Grid Real Plant
open scoped Classical
variable {V I C : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Rows Factory Restrict
variable (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R l : ℕ} [NeZero (size n k)] {a A η X B g : ℝ}



variable {s t : ℕ} {F : Finset V} {d : ℝ}


open ErdosAsymptotic.Colour


variable (h : Fits n k U T R) (hi : Bool → ℕ)
    (sum : hi true + hi false = 2*cut k U) (J m : ℕ)

theorem mirror (hpos : ∀ b, 4*m*(100*k) < hi b) (x : V → Fin (size n k))
    (v : V) (hx : hi (!c) - m*(100*k) < (game S rows h hi sum J x).time (!c) v) :
    (game S rows h hi sum J x).time c v ≤ hi c + m*(100*k) := by
  have hu := hpos true
  have hv := hpos false
  rw [Nat.mul_assoc] at hu hv
  let p (b : Bool) := if b = c then hi b + m*(100*k) else hi b - m*(100*k)
  have he : p true + p false = 2*cut k U := by
    unfold p
    cases c <;> simp only [Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true] <;> omega
  have ho := opposite h _ (speed_le S.fresh h.nonzero v) (speed_pos S.fresh h.nonzero v) p he (x v)
  have he' : (game S rows h hi sum J x).time false v ≤ p false ↔
      ¬ (game S rows h hi sum J x).time true v ≤ p true := ho
  cases c
  · apply he'.mpr
    exact not_le.mpr hx
  exact of_not_not (fun h' => (not_le.mpr hx) (he'.mpr h'))

theorem urgent_rank (hpos : ∀ b, 4*m*(100*k) < hi b) (x : V → Fin (size n k))
    (he : urgent (game S rows h hi sum J x) (speed S.fresh R) c m d n) :
    risk S rows c n k U T R (5*m) (hi c + m*(100*k)-1) d (reflect c x) := by
  let G := game S rows h hi sum J x
  let N := run n k U R S (rows c) (span k U T) 0
  let y := reflect c x
  have hp := hpos c
  have h₁ : hi c + m*(100*k)-1-5*m*(100*k) = hi c-1-4*m*(100*k) := by
    rw [Nat.mul_assoc] at hp
    rw [Nat.mul_assoc 5,Nat.mul_assoc 4];omega
  unfold risk
  rw [h₁,Nat.sub_add_cancel (by omega : 1 ≤ hi c + m*(100*k))]
  rcases he with hi'|⟨i,v,hv,w,hw,hn,hb,hb',hv',hw'⟩
  · obtain ⟨i,hi',hh⟩ := cover_rank S rows c h hi sum J m hp x hi'
    exact ⟨i,hi',warning_mono _ _ _ hh (by omega)⟩
  have ht : above N (S.edge i.val) (hi c-1-4*m*(100*k)) y := by
    intro u hu
    have hb₀ : hi c < G.time c u := lt_of_not_ge fun h₁ =>
      (Bool.not_eq_self c).mp ((i.property.2 u hu).symm.trans ((G.exactCut c u).mp h₁))
    change hi c-1-4*m*(100*k) < G.time c u
    omega
  have hh (z) (hz : z ∈ G.edge i.val) (hb : G.blocked (!c) z) :
      z ∈ tails N (S.edge i.val) (hi c + m*(100*k)) y := by
    obtain ⟨j,hj,hz',hu⟩ := blocks_tail c G i z hz hb
    exact mem_filter.mpr ⟨hz,j,hj,hz',fun w hw hn =>
      (hu w (mem_erase.mpr ⟨fun eq => hn (eq.symm ▸ hz),hw⟩)).trans (Nat.le_add_right _ _)⟩
  exact ⟨i.val,i.property.1,ht,Or.inr ⟨ht,v,hh v hv hb,w,mem_erase.mpr ⟨hn,hh w hw hb'⟩,
    mirror S rows c h hi sum J m hpos x v hv',mirror S rows c h hi sum J m hpos x w hw'⟩⟩

end Barrier.ShortCut
