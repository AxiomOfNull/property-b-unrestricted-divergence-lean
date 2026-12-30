import Barrier.Stages
import Barrier.Reflected
noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Arena
variable {n k U T R : ℕ} [NeZero (size n k)] (S : Restrict.Board V I)
    (rows : Bool → Finset I) (h : Fits n k U T R) (cutoff : Bool → ℕ)
    (sum : cutoff true + cutoff false = 2*cut k U) (a : Bool → ℕ) (m J j₀ : ℕ)

def failureRate (h : Fits n k U T R) (cutoff : Bool → ℕ)
    (sum : cutoff true + cutoff false = 2*cut k U) (a : Bool → ℕ) (m J j₀ : ℕ) :=
  pr (fun x => exceptional S (game S rows h cutoff sum J x) a m j₀)

def liveEvent (n k U T R : ℕ) [NeZero (size n k)] (a cutoff : Bool → ℕ) (j₀ : ℕ)
    (allow : Bool → I → I → Prop) (c : Bool) :=
  occurs (run n k U R S (rows c) (span k U T) 0) (span k U T)
    (family rows c j₀) (schedule S (100*k) (a c) (cutoff c) (allow c))

theorem fixed_cut (bad : S.bad) (allow : Bool → I → I → Prop)
    (hc : ∀ c, a c ≤ cutoff c) (hu : ∀ c, cutoff c ≤ span k U T)
    (hm : 100 ≤ m) (hj : 4*m ≤ J) :
    1 ≤ failureRate S rows h cutoff sum a m J j₀ +
      ∑ c, pr (liveEvent S rows n k U T R a cutoff j₀ allow c) := by
  let Q x := exceptional S (game S rows h cutoff sum J x) a m j₀
  let P c x := liveEvent S rows n k U T R a cutoff j₀ allow c (reflect c x)
  have he (c) : pr (P c) = pr (liveEvent S rows n k U T R a cutoff j₀ allow c) :=
    invariant c _
  have h₁ : pr (fun x : V → Fin (size n k) => True) = 1 := by simp [pr,bit]
  rw [← h₁]
  refine le_trans (union_two Q (fun x => ∃ c ∈ univ, P c x) ?_) (add_le_add le_rfl ?_)
  · intro x _
    let A := game S rows h cutoff sum J x
    rcases alternative S A a m j₀ bad rfl hc hm hj with hh|⟨c,hh⟩
    · exact Or.inl hh
    exact Or.inr ⟨c,mem_univ _,scheduled (S:=S) (M:=run n k U R S (rows c) (span k U T) 0)
      (x:=reflect c x) (A:=A) (rows:=rows) (allow c) rfl rfl rfl rfl rfl (hu c) hh⟩
  exact (union_bound (I:=univ) (Q:=P) (fun _ hh => hh)).trans_eq
    (sum_congr rfl fun c _ => he c)

theorem choose_sign (bad : S.bad) (allow : Bool → I → I → Prop)
    (hc : ∀ c, a c ≤ cutoff c) (hu : ∀ c, cutoff c ≤ span k U T)
    (hm : 100 ≤ m) (hj : 4*m ≤ J)
    (hex : failureRate S rows h cutoff sum a m J j₀ ≤ 1/2) :
    ∃ c, 1/4 ≤ pr (liveEvent S rows n k U T R a cutoff j₀ allow c) := by
  have h₁ := fixed_cut S rows h cutoff sum a m J j₀ bad allow hc hu hm hj
  rw [Fintype.sum_bool] at h₁
  by_contra! hh
  linarith only [h₁,hex,hh true,hh false]

end Barrier.Factory
