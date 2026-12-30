import Barrier.InvoiceBound

noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid Restrict Real Arena
open scoped Classical
variable {V I W : Type} [DecidableEq V] [Fintype V] [Fintype I] [Fintype W]

variable (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R j₀ lo hi : ℕ} [NeZero (size n k)]
    {A K α m g η X B p d ε : ℝ}

open Sign
variable (σ : Screen (I × I) W (kernel (pairBias S) univ)) {z : W → V → Bool}


open Plant Series

def active (n k U T R : ℕ) [NeZero (size n k)] (lo hi j₀ : ℕ)
    (allow : I → I → Prop) :=
  occurs (run n k U R S (rows c) (span k U T) 0) (span k U T)
    (family rows c j₀) (schedule S (100*k) lo hi allow)

theorem sufficient_mass (h : RangeData S rows n k U T R j₀ hi g)
    (ha : 0 < α) (hp : 0 < p) (hz : Full (pairBias S) σ z)
    (ht : (invoice S rows c (approve S q rows c σ d) h ha.le lo σ (test S q c σ)).total + p ≤ 1/4)
    (hf : 1/4 ≤ pr (active S rows c n k U T R lo hi j₀ (approve S q rows c σ d))) :
    d ≤ part S q (!c) (blockF S q rows c σ d) := by
  let M := run n k U R S (rows c) (span k U T) 0
  let Z := schedule S (100*k) lo hi (approve S q rows c σ d)
  let G := family rows c j₀
  let D := invoice S rows c (approve S q rows c σ d) h ha.le lo σ (test S q c σ)
  by_contra hn
  have hc : ∀ x ∈ G, (Z x).Covers M (fun _ => False) False := by
    intro x _ v hv j _ hu he
    exact (hn (approve_fresh S q rows c σ (i:=x.1) (j:=j) (v:=v) hv hu he).2.2).elim
  have paid := D.pays ha (by exact_mod_cast h.fits.pos) (fun _ => False) (fun _ => False)
    hc (interior S (rows c) _ _ h.fits) hz
  have h₀ : pr (supply M G Z (speed S.fresh R) α n (fun _ => False) (fun _ => False)) = 0 := by
    simp [pr,supply,Stage.supplied,bit,E]
  have h₁ := hf.trans paid
  rw [h₀,add_zero] at h₁
  exact (lt_add_of_pos_right D.total hp).not_ge (ht.trans h₁)

end Barrier.Factory
