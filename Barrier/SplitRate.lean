import Barrier.Mirror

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


def rest (G : Arena V I) (r : V → ℕ) (lo : Bool → ℕ) (m j₀ : ℕ) (d n : ℝ) :=
  Arena.exceptional S G lo m j₀ ∧ ∀ b, ¬ urgent G r b m d n

def remainder (h : Fits n k U T R) (hi : Bool → ℕ)
    (sum : hi true + hi false = 2*cut k U) (lo : Bool → ℕ) (m J j₀ : ℕ) (d : ℝ) :=
  pr (fun x => rest S (game S rows h hi sum J x) (speed S.fresh R) lo m j₀ d n)

variable (h : Fits n k U T R) (hi : Bool → ℕ)
    (sum : hi true + hi false = 2*cut k U) (lo : Bool → ℕ) (m J j₀ : ℕ)

theorem split_rate (hp : ∀ c, 4*m*(100*k) < hi c) (d : ℝ) :
    failureRate S rows h hi sum lo m J j₀ ≤ remainder S rows h hi sum lo m J j₀ d +
      ∑ c, pr (risk S rows c n k U T R (5*m) (hi c+m*(100*k)-1) d) := by
  let P c := risk S rows c n k U T R (5*m) (hi c+m*(100*k)-1) d
  let Z x := rest S (game S rows h hi sum J x) (speed S.fresh R) lo m j₀ d n
  refine (Arena.union_two Z (fun x => ∃ c ∈ univ, P c (reflect c x)) ?_).trans
    (add_le_add le_rfl ?_)
  · intro x hx
    by_cases he : Z x
    · exact Or.inl he
    have hu : ¬∀ c, ¬urgent (game S rows h hi sum J x) (speed S.fresh R) c m d n :=
      fun hh => he ⟨hx,hh⟩
    obtain ⟨c,hc⟩ := not_forall.mp hu
    exact Or.inr ⟨c,mem_univ _,urgent_rank S rows c h hi sum J m hp x (not_not.mp hc)⟩
  exact (union_bound (I:=univ) (Q:=fun c x => P c (reflect c x)) (fun _ h => h)).trans_eq
    (sum_congr rfl fun c _ => invariant c _)

end Barrier.ShortCut
