import Barrier.Residual

noncomputable section
namespace Barrier.Restrict
open Real Finset ErdosAsymptotic.Grid
variable {V I : Type} [DecidableEq V] [Fintype I]

namespace Board
open scoped Classical
variable (s : Board V I) (z : ℝ)

def side (c : Bool) : Side I where
  w i := z^2 * (1/2:ℝ)^(s.edge i).card * bit (s.live c i)
  marks := s.one
  nn i := mul_nonneg (by positivity) (bit_nn _)

theorem shorter (x : V) (i : I) :
    (1/2:ℝ)^((s.edge i).erase x).card =
    (1/2:ℝ)^(s.edge i).card * (1 + bit (s.hit x i)) := by
  by_cases h : s.hit x i
  · have he : (s.edge i).card = ((s.edge i).erase x).card+1 := (card_erase_add_one h).symm
    rw [bit_pos h,he,pow_succ];ring
  rw [bit_neg h,erase_eq_of_notMem h];ring

theorem stay (x : V) (b c : Bool) (i : I) : ((s.keep x b).side z c).w i = (s.side z c).w i := rfl

theorem double (x : V) (c : Bool) (i : I) :
    ((s.paint x c).side z c).w i = (s.side z c).w i * (1+bit (s.hit x i)) := by
  simp only [side,paint,shorter,imp_true_iff,and_true]
  ring

theorem kill (x : V) (c : Bool) (i : I) :
    ((s.paint x (!c)).side z c).w i = (s.side z c).w i * (1-bit (s.hit x i)) := by
  simp only [side,paint,shorter]
  by_cases h : s.hit x i <;> cases c <;> simp [h,bit]

theorem single (x : V) (c : Bool) :
    Single (s.hit x) (s.side z c) ((s.keep x false).side z c)
      ((s.paint x c).side z c) ((s.paint x (!c)).side z c) :=
  ⟨fun _ => rfl,fun _ => ⟨rfl,rfl⟩,fun _ => rfl,s.double z x c,s.kill z x c⟩

def keep₂ (x y : V) := (s.keep x true).keep y true
def paint₂ (x y : V) (c : Bool) := (s.paint x c).paint y (!c)

theorem hit_paint {x y : V} (hne : x ≠ y) (c : Bool) :
    (s.paint x c).hit y = s.hit y := by
  funext i; simp [paint,hit,hne.symm]

theorem dual {x y : V} (hne : x ≠ y) (c : Bool) :
    Pair (s.hit x) (s.hit y) (s.side z c) ((s.keep₂ x y).side z c)
      ((s.paint₂ x y c).side z c) ((s.paint₂ x y (!c)).side z c) := by
  refine ⟨fun _ => rfl,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · simp [side,keep₂,keep,paint₂,paint]
  · rw [paint₂,kill,double,hit_paint s hne]
  rw [paint₂,Bool.not_not,double,kill,hit_paint s hne]

theorem mark_keep₂ (x y : V) :
    (s.keep₂ x y).mark = fun i j => s.mark i j ∨
        s.hit x i ∧ s.hit x j ∨ s.hit y i ∧ s.hit y j := by
  rw [keep₂,mark_keep,mark_keep]
  funext i j
  exact propext or_assoc

theorem mark_paint₂ {x y : V} (hx : x ∈ s.fresh) (hy : y ∈ s.fresh)
    (hne : x ≠ y) (c : Bool) : (s.paint₂ x y c).mark = s.mark := by
  rw [paint₂,mark_paint (s:=s.paint x c) (x:=y) (mem_erase.mpr ⟨hne.symm,hy⟩),mark_paint hx]

end Board
end Barrier.Restrict
