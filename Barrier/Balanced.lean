import Barrier.BudgetV

noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid Restrict Real Arena
open scoped Classical
variable {V I W : Type} [DecidableEq V] [Fintype V] [Fintype I] [Fintype W]

variable (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R j₀ lo hi : ℕ} [NeZero (size n k)]
    {A K α m g η X B p d ε : ℝ}

open Sign Plant Series

variable {H : ℝ}

def usual (n : ℕ) (g : ℝ) (c : Bool) :=
  univ.filter fun i => S.live c i ∧ |S.width q i - n| < g*n

/-- Only the raw rank experiment occurs here. The mesh may depend on the board. -/
def Balanced (n j₀ T R : ℕ) (g : ℝ) :=
  ∃ (k U M J : ℕ) (_ : NeZero (size n k)) (h : Fits n k U T R)
    (lo hi : Bool → ℕ) (sum : hi true + hi false = 2*cut k U),
    (∀ c, lo c ≤ hi c) ∧ (∀ c, hi c+(j₀+1)*(100*k) ≤ span k U T) ∧
    100 ≤ M ∧ 4*M ≤ J ∧ 2*((U:ℝ)+T)*g ≤ 1 ∧
    2*(∑ v, speed S.fresh R v) ≤ k ∧
    |radius n U T| ≤ 1/200 ∧ 800*(radius n U T)^2*n ≤ 1 ∧
    failureRate S (usual S q n g) h hi sum lo M J j₀ ≤ 1/2

theorem prepare_balanced (hs : Pruned q S A n η X B g) (hr : q.R = (R:ℝ)) (hA : 0 < A)
    (hg : 0 < g) (hg' : g ≤ 1/2) (hv : 2*g*n ≤ n/H)
    (ha : 0 < α) (hp : 0 < p) (hd : 0 < d)
    (hk : Enough A K d j₀) (hb : loadBound q A α d X B j₀ + p ≤ 1/4)
    (hrow : rowThreshold A η α p T ≤ n)
    (hcut : Balanced S q n j₀ T R g) :
    Prepared S q n A (log 1.1) K α p d g η H := by
  obtain ⟨k,U,M,J,inst,h,lo,hi,sum,hl,hu,hM,hJ,hsmall,hmesh,hspan,hδ,hf⟩ := hcut
  let rows := usual S q n g
  have live (b) (i) (hi : i ∈ rows b) : S.live b i := (mem_filter.mp hi).2.1
  have data (c : Bool) : RangeData S rows n k U T R j₀ (hi c) g := by
    refine ⟨h,hg.le,hg',hsmall,hspan,hu c,hmesh,?_⟩
    intro b i hi'
    rw [velocity_eq S hs.reduced.sound hr i]
    exact (mem_filter.mp hi').2.2.le
  have hex (c : Bool) := select S q rows c hs hr hA live (data c) ha hp hd hδ (lo c) hk hb
  choose allow paid using hex
  exact ⟨k,U,T,R,M,J,j₀,inst,h,rows,lo,hi,sum,allow,hl,hu,hM,hJ,hf,hsmall,hv,hmesh,hrow,
    hk.time,hk.row,paid⟩

end Barrier.Factory
