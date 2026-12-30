import Barrier.Funding

noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Real Restrict Arena Plant Series
variable (S : Board V I) (q : Rates) (rows : Bool → Finset I)
  {n k U T R : ℕ} [NeZero (size n k)] {A η X B g a K α p m H : ℝ}

def Prepared (n : ℕ) (A a K α p m g η H : ℝ) : Prop :=
  ∃ (k U T R M J j₀ : ℕ) (_ : NeZero (size n k))
    (h : Fits n k U T R) (rows : Bool → Finset I) (lo hi : Bool → ℕ)
    (sum : hi true + hi false = 2*cut k U) (allow : Bool → I → I → Prop),
    (∀ c, lo c ≤ hi c) ∧ (∀ c, hi c+(j₀+1)*(100*k) ≤ span k U T) ∧
    100 ≤ M ∧ 4*M ≤ J ∧ failureRate S rows h hi sum lo M J j₀ ≤ 1/2 ∧
    2*((U:ℝ)+T)*g ≤ 1 ∧ 2*g*n ≤ n/H ∧ 2*(∑ v, speed S.fresh R v) ≤ k ∧
    rowThreshold A η α p T ≤ n ∧
    scaleCost A (j₀+1)*160 ≤ K*m ∧ scaleCost A (j₀+1) ≤ K ∧
    ∀ c, 1/4 ≤ pr (liveEvent S rows n k U T R lo hi j₀ allow c) →
      Funded S q rows n k U T R (lo c) (hi c) j₀ c A a K α p m g (allow c)

theorem project (hA : 0 < A) (hs : Pruned q S A n η X B g)
    (hg : 0 < g) (hg' : g ≤ 1) (hm : 0 < m) (ha : 0 < α) (hp : 0 < p)
    (h : Prepared S q n A a K α p m g η H) :
    Realization S a K α p n η X H (X/m) (B/m) := by
  obtain ⟨k,U,T,R,M,J,j₀,_,h,rows,lo,hi,sum,allow,hc,hu,hM,hj,hex,
    hsmall,hv,hgrid,hb,hk,hk',hcost⟩ := h
  obtain ⟨c,hw⟩ := choose_sign S rows h hi sum lo M J j₀ hs.reduced.sound.blocked allow hc
    (fun c => (Nat.le_add_right _ _).trans (hu c)) hM hj hex
  have hdata := fund S q rows h hA hs hg.le hg' hsmall hm hk hk' ha hp hv hgrid hb (hcost c hw)
  obtain ⟨J',C,Y,W,_,_,_,_,M',F,μ,w,q',Z,row,B',σ,z,P,E,hg₀,hv₀,ht,hb₀,hbud,
    hh,hτ,hf,hr,hg',he⟩ := hdata
  exact ⟨J',C,I × ℕ,Y,W,inferInstance,inferInstance,inferInstance,inferInstance,
    size n k,span k U T,off n k,100*k,j₀+1,inferInstance,M',
    run n k U R S (rows c) (span k U T) 0,_,speed S.fresh R,F,μ,w,q',Z,
    family rows c j₀,schedule S (100*k) (lo c) (hi c) (allow c),row,B',σ,z,P,E,rfl,
    hg₀,hv₀,ht,hb₀,hbud,interior S (rows c) (span k U T) 0 h,hh,hτ,hf,hr,
    aligned S rows c (allow c) (hu c),hg',he.trans hw⟩

end Barrier.Factory
