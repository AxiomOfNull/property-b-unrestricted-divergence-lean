import Barrier.OtherPrice

noncomputable section
namespace Barrier.ShortCut
open Finset ErdosAsymptotic.Grid Real Plant
open scoped Classical
variable {V I C : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Rows Factory Restrict
variable (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R l : ℕ} [NeZero (size n k)] {a A η X B g : ℝ}



variable {s t : ℕ} {F : Finset V} {d : ℝ}




open Arena



variable {Z J m j : ℕ}

theorem usual_large (h : Fits n k U T R) (hs : Pruned q S A n η X B g)
    (hr : q.R = (R:ℝ)) (hg : g ≤ 1/2) (hu : 0 < U) (i : I) (hi : i ∈ usual S q n g c) :
    1 < (S.edge i).card := by
  have hf : |velocity (speed S.fresh R) (S.edge i)-n| ≤ g*n := by
    rw [velocity_eq S hs.reduced.sound hr i]
    exact (mem_filter.mp hi).2.2.le
  have hl : 100*(R:ℝ) ≤ n := by
    exact_mod_cast (show 100*R ≤ n from (Nat.mul_le_mul_right R (by omega : 100 ≤ 100*U)).trans h.left)
  by_contra! hn
  have hh : ((S.edge i).card:ℝ) ≤ 1 := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by exact_mod_cast h.pos
  linarith only [hp,(abs_le.mp hf).1,hl,mul_le_mul_of_nonneg_right hg hp.le,
    size_cap S h (S.edge i),mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) R)]

theorem remainder_bound (h : Fits n k U T R) (hi : Bool → ℕ)
    (sum : hi true + hi false = 2*cut k U) (hz : Fits n k U Z R)
    (hs : Pruned q S A n η X B g) (hA : 0 < A) (hr : q.R = (R:ℝ))
    (hg : 0 ≤ g) (hg' : g ≤ 1/2) (hsmall : 2*((U:ℝ)+Z)*g ≤ 1)
    (hb : 3*strip n U Z R ≤ 1) (hp : 0 < U) (hm : 4*m ≤ J)
    (hu : ∀ c, hi c+J*(100*k)+2*J*(100*k) ≤ span k U Z)
    (d : ℝ) (j : ℕ) :
    remainder S (usual S q n g) h hi sum (fun _ => 0) m J j d ≤
      pr (fun x => leftOver (game S (usual S q n g) h hi sum J x) m j) +
      2*cost S n k U Z R J A g := by
  let P := other S q
  let Q c x := P c n k U Z R J g (reflect c x)
  have hz' := fun b => usual_large S q b h hs hr hg' hp
  have ht : 2*J*(100*k) ≤ span k U Z := by have := hu true;omega
  refine (union_two _ (fun x => ∃ c ∈ univ, Q c x)
    (left_cover S q h hi sum m J j Z hm hu hz' (d:=d))).trans (add_le_add le_rfl ?_)
  refine (union_bound (I:=univ) (Q:=Q) (fun _ h => h)).trans ?_
  have hu' (c) : pr (Q c) ≤ cost S n k U Z R J A g :=
    (invariant c (P c n k U Z R J g)).le.trans
      (other_price S q c hz hs hA hr hg hsmall hb ht)
  rw [Fintype.sum_bool,two_mul]
  exact add_le_add (hu' true) (hu' false)

end Barrier.ShortCut
