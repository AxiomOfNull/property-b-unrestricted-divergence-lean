import Barrier.PairProduct
import Barrier.Detected
import Barrier.Reseed
noncomputable section
namespace Barrier.Rows
open Finset ErdosAsymptotic.Grid
open scoped Classical
variable {V R ι : Type} [Fintype V] [DecidableEq V] {D : ℕ} [NeZero D]
    (M : System V (Fin D) R) (F : Finset V)

open Triples Plant
variable {r b : V → ℕ} {n Q H e : ℝ} {L : ℕ} {hn : 0 < velocity r F}

open ErdosAsymptotic.Colour
variable {s t u j : ℕ}

open Arena
def front (D : ℕ) (r : V → ℕ) (s u : ℕ) :=
  (multiplier F r D s u)^3 * (3/width s u+boost*velocity r F/D) * overhead

def pairWeight (E : Finset V) (D : ℕ) (r : V → ℕ) (x : ℝ) (s u w : ℕ) :=
  front F D r s u * (D:ℝ) * ((1/2:ℝ)^(F ∪ (E \ F)).card * Real.exp
       ((x+2*(s:ℝ)/D)*(velocity r (E \ F)-velocity r F)+
        50*(((F ∩ E).card:ℝ)+(2*(w:ℝ)/D-2*(s:ℝ)/D)*velocity r (E \ F))))

def screenWeight (E Fresh : Finset V) (c δ : ℝ) (z : V → Bool) :=
  Sign.likelihood (biasPair F E Fresh c) z *
    Sign.factor (biasPair F E Fresh c) (polarity F) δ z

theorem screen_nn (E Fresh : Finset V) {c : ℝ} (hc : |c| ≤ 49/50) (δ : ℝ) (z : V → Bool) :
    0 ≤ screenWeight F E Fresh c δ z := by
  refine mul_nonneg (prod_nonneg fun v _ => ?_) (Real.exp_pos _).le
  have hh := abs_le.mp (bias_small F E Fresh hc v)
  cases z v <;> simp [Sign.sign] <;> linarith

theorem Profile.weight {c x δ : ℝ} {z : V → Bool} (h : Profile M r c x z)
    (ht : Band M b r L) {w g : ℕ} (hs : s ≤ w) (hw : w ≤ L)
    (hf : ∀ v ∈ M.fresh, r v = 1) (hc : |c| ≤ 49/50)
    (i : V × R) (hd : |x+2*(s:ℝ)/D| ≤ δ) :
    (ordinary s j g).cost M F r * exterior M w (resid M F i) * D ≤
      pairWeight F (M.edge i.2) D r x s (s+1+j*g) w *
        screenWeight F (M.edge i.2) M.fresh c δ z := by
  have hh := Profile.pair M F h ht hs hw hf hc (M.edge i.2) s hd
  have hn : 0 ≤ front F D r s (s+1+j*g)*(D:ℝ) := by
    have hi := overhead_pos
    unfold front multiplier velocity boost width;positivity
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hh hn).trans_eq ?_)
  · simp only [Frame.cost,ordinary,insidePrice,front,resid]
    push_cast;exact le_of_eq (by ring)
  unfold pairWeight screenWeight
  ring

def tracePrice (n e : ℝ) := 288*1*e^2*(Real.log (n+n)-Real.log n+2)
theorem trace_nn (hp : 0 < n) (e : ℝ) : 0 ≤ tracePrice n e := by
  have hh := sub_nonneg.mpr (Real.log_le_log hp (show n ≤ n+n by linarith))
  unfold tracePrice;positivity

end Barrier.Rows
