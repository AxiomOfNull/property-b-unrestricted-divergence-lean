import Barrier.FixedCut
import Barrier.ResidualGap
import Barrier.FactoryProfile
noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Arena Real
variable (S : Restrict.Board V I) (rows : Bool → Finset I)
  {n k U T R : ℕ} [NeZero (size n k)]

def priced (S : Restrict.Board V I) (rows : Bool → Finset I)
    (n k U T R : ℕ) [NeZero (size n k)] (lo hi j₀ : ℕ) (c : Bool)
    (a K α p η X H A₁ A₂ : ℝ) (allow : I → I → Prop) : Prop :=
  let N := run n k U R S (rows c) (span k U T) 0
  let r := speed S.fresh R
  let D := size n k
  let L := span k U T
  let G := family rows c j₀
  let Yt := schedule S (100*k) lo hi allow
  ∃ (J C Y W : Type) (_ : Fintype J) (_ : Fintype C) (_ : DecidableEq C) (_ : Fintype W)
    (M : System V (Fin D) J) (F : C → Finset V) (μ : Law C)
    (w : J → ℝ) (q : ℕ → ℝ) (Z : Fin L → ℝ) (row : I → Prop)
    (B : Y → V → ℝ) (σ : Sign.Screen Y W (Sign.kernel B univ))
    (z : W → V → Bool) (P : W → Prop)
    (E : Expense N r α n L (off n k) G Yt σ P),
    RegularGrid M (fun v => base n k U (r v)) r F μ w q L a K α n η X H A₁ A₂ ∧
    (∀ c, velocity r (F c) ≤ 2*n) ∧
    (∀ c (t : Fin L) (j : Fin (j₀+1)), -(∑ v ∈ F c, delta M (back (100*k) t j) v) ≤ Z t) ∧
    (∀ t : Fin L, ∀ c, ((j₀+1:ℕ):ℝ)*(6*n/D*exp (Z t))*(1/2:ℝ)^(F c).card = q t.val * μ.p c) ∧
    rowBudget M / (M.limit+1:ℝ) ≤ α*p ∧ Sign.Full B σ z ∧
    N.time = M.time ∧ N.fresh = M.fresh ∧
    (∀ i ∈ N.rows, row i → ∃ j ∈ M.rows, N.edge i = M.edge j) ∧
    (∀ i ∈ G, (Yt i).Covers N row (∃ c, F c = (Yt i).F)) ∧ E.total+p ≤ 1/4

theorem realizes (h : Fits n k U T R) {lo hi : Bool → ℕ} {m J j₀ : ℕ}
    (sum : hi true + hi false = 2*cut k U)
    (bad : S.bad) (hc : ∀ c, lo c ≤ hi c)
    (hu : ∀ c, hi c+(j₀+1)*(100*k) ≤ span k U T)
    (hm : 100 ≤ m) (hj : 4*m ≤ J)
    (hex : failureRate S rows h hi sum lo m J j₀ ≤ 1/2)
    {a K α p η X H A₁ A₂ : ℝ}
    (hcost : ∀ c, ∃ allow, priced S rows n k U T R (lo c) (hi c) j₀ c a K α p η X H A₁ A₂ allow) :
    Realization S a K α p n η X H A₁ A₂ := by
  choose allow Hc using hcost
  obtain ⟨c,hw⟩ := choose_sign S rows h hi sum lo m J j₀ bad allow hc
    (fun c => (Nat.le_add_right _ _).trans (hu c)) hm hj hex
  obtain ⟨J',C,Y,W,_,_,_,_,M,F,μ,w,q,Z,row,B,σ,z,P,E,hg,hv,ht,hb,hbud,
    hh,hτ,hf,hr,hg',he⟩ := Hc c
  exact ⟨J',C,I × ℕ,Y,W,inferInstance,inferInstance,inferInstance,inferInstance,
    size n k,span k U T,off n k,100*k,j₀+1,inferInstance,M,
    run n k U R S (rows c) (span k U T) 0,_,speed S.fresh R,F,μ,w,q,Z,
    family rows c j₀,schedule S (100*k) (lo c) (hi c) (allow c),row,B,σ,z,P,E,rfl,
    hg,hv,ht,hb,hbud,interior S (rows c) (span k U T) 0 h,hh,hτ,hf,hr,
    aligned S rows c (allow c) (hu c),hg',he.trans hw⟩

end Barrier.Factory
