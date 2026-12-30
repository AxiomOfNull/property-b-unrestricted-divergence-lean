import Barrier.Regions


noncomputable section
namespace Barrier.Arena
open Finset ErdosAsymptotic.Exchange ErdosAsymptotic.Colour
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

open Rows
open scoped Classical
variable {D L : ℕ} [NeZero D] {A : Arena V I} {c : Bool} {b : I} {s j : ℕ}
    {P : I → Prop} {x : V → Fin D} {M : System V (Fin D) I}
    {a v : V}

open ErdosAsymptotic.Grid

structure Stage (V I : Type) where
  F : Finset V
  j : ℕ
  g : ℕ
  stops : Finset ℕ
  start : ℕ → ℕ
  allow : I → Prop

namespace Stage
variable (B : Stage V I) (M)

def hit (L k : ℕ) (x : V → Fin D) :=
  ∃ (A : Arena V I) (c : Bool) (b : I),
    A.edge = M.edge ∧ A.time c = stamp M x ∧ A.rows c = M.rows ∧ A.edge b = B.F ∧
    A.step = B.g ∧ A.cut c ≤ L ∧ minAt M B.F (B.start k+1) x ∧
    A.Wins c b (B.start k+1) B.j

def rejected := restrictTo M (fun i => ¬ B.allow i)
def kept := restrictTo M B.allow
def tooMuch (r : V → ℕ) (α n : ℝ) :=
  4*(4*α)*n < ∑ v ∈ B.F \ M.fresh, (r v:ℝ)

def localFrame (r : V → ℕ) (α n : ℝ) (k : ℕ) :=
  if B.tooMuch M r α n then ordinary (B.start k) B.j B.g else
    fourthFrame (B.start k) B.j B.g (48*α*n)
def localSystem (r : V → ℕ) (α n : ℝ) :=
  if B.tooMuch M r α n then M else B.kept M
def localLoss (r : V → ℕ) (α n : ℝ) (x : V → Fin D) :=
  ∃ k ∈ B.stops, (B.localFrame M r α n k).event (B.localSystem M r α n) B.F r x

def badTest (L : ℕ) := watched (B.rejected M) B.F L B.j B.g B.stops B.start
def Covers (row : I → Prop) (C : Prop) :=
  ∀ v ∈ M.fresh, ∀ i ∈ M.rows, B.allow i → contact M B.F v i → row i ∧ C

def supplied (r : V → ℕ) (α n : ℝ) (row : I → Prop) (C : Prop) (x : V → Fin D) :=
  C ∧ ∃ k ∈ B.stops, RichAt (restrictTo M row) B.F r α n (B.start k+1) B.j B.g x

theorem high {α n : ℝ} {r : V → ℕ} (ha : 0 < α) (hn : 0 < n)
    {row : I → Prop} {C : Prop} (hf : B.Covers M row C)
    {k} (hk : k ∈ B.stops) (hm : minAt M B.F (B.start k+1) x)
    (hl : ¬ B.tooMuch M r α n)
    (ho : ¬ Opportunity (B.kept M) B.F r (B.start k+1+B.j*B.g) B.g x ≤ 48*α*n) :
    B.supplied M r α n row C x := by
  let U := B.kept M
  let T := restrictTo M (fun _ => False)
  let u := B.start k+1+B.j*B.g
  have hh (v) (hv : v ∈ M.fresh) (i) (hi : i ∈ U.rows)
      (hc : contact U B.F v i) : row i ∧ C :=
    hf v hv i ((in_restrict M).mp hi).1 ((in_restrict M).mp hi).2 hc
  unfold tooMuch at hl
  have he := fresh_cover U B.F (restrictTo M row) rfl rfl (fun v hv i hi hc =>
    (in_restrict M).mpr ⟨((in_restrict M).mp hi).1,(hh v hv i hi hc).1⟩) r u B.g x
  refine ⟨?_,k,hk,hm,le_of_not_gt hl,?_⟩
  · by_contra hc
    have hle := fresh_cover U B.F T rfl rfl (fun v hv i hi h' =>
      (hc (hh v hv i hi h').2).elim) r u B.g x
    have hz : Opportunity T B.F r u B.g x = 0 := by
      refine sum_eq_zero fun a _ => mul_eq_zero_of_right _ (fee_void T _ _ _ _ _ ?_)
      intro i hi
      exact ((in_restrict M).mp hi).2.elim
    rw [hz] at hle
    change Opportunity (B.kept M) B.F r (B.start k+1+B.j*B.g) B.g x ≤
      0 + ∑ v ∈ B.F \ M.fresh,(r v:ℝ) at hle
    linarith only [hle,hl,ho,mul_pos ha hn]
  change Opportunity (B.kept M) B.F r (B.start k+1+B.j*B.g) B.g x ≤
    Opportunity (restrictTo M row) B.F r (B.start k+1+B.j*B.g) B.g x +
    ∑ v ∈ B.F \ M.fresh,(r v:ℝ) at he
  linarith only [hl,ho,he]

end Stage
end Barrier.Arena
