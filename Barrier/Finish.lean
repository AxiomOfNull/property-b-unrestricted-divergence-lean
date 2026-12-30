import Barrier.FinalAccount

/-! The parameters l and m depend on A alone. All rank choices except
the grid refinement are uniform in the pruned instance. -/
noncomputable section
namespace Barrier
open Close Factory Restrict Finset ShortCut Rows
open scoped Classical

theorem two_tests : TwoTests := by
  intro A hA
  obtain ⟨l,m,hl,hm,h₁,h₂,h₃⟩ := choose_levels A (show 0 < allot by unfold allot;norm_num)
  refine ⟨l,m,hm,?_⟩
  intro η X B H hη _ _ _ _ hH b _
  let R := ⌈1/η⌉₊
  have hr : 0 < R := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨N,hN⟩ := choose_clock hA hH hr b l m
  let T := baseLen b l m
  refine ⟨T,N,?_⟩
  intro n hn hn'
  obtain ⟨J,p⟩ := hN n hn hn'
  let Z := extend T J
  obtain ⟨hg,hg'⟩ := slack_bounds J
  refine ⟨slack J,hg,by linarith only [hg'],p.smallH,?_⟩
  intro V I _ _ _ q S hs
  obtain ⟨k,hk,inst,ht,hf⟩ := arbitrarily_fine S n R
    (Fintype.card V * ∑ v, speed S.fresh R v) hn'
  have hz : T ≤ Z := Nat.le_add_right _ _
  have h₀ := p.fits hk hz
  refine ⟨k,20*J,Z,J,inst,h₀,p.fits hk le_rfl,hz,p.room.1,le_rfl,p.room.2.1,
    p.small,hf,p.radial.1,p.radial.2,p.strip_small,?_⟩
  intro i hi hsum
  exact ⟨(p.horizon hk hi).1,p.account h₀ S q hf ht hs.scale.speed hs
    hm hl (h₁ J) (h₂ J) (h₃ n k (20*J) T) i hi hsum⟩

theorem unrestricted : Goal901 ∧ Goal629 := of_two_tests two_tests
theorem erdos901 : Goal901 := unrestricted.1
theorem erdos629 : Goal629 := unrestricted.2
theorem m_diverges : Diverges m := semantic901.mp erdos901
theorem list_diverges : Diverges Nlist := semantic629.mp erdos629
end Barrier
