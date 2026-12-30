import Barrier.TraceScreen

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

variable {I X : Type} [Fintype X] {B : I → V → ℝ}
  {σ : Sign.Screen I X (Sign.kernel B univ)} {z : X → V → Bool}

/-- Finite form of the screened tilted estimate. The price of a rare
edge event is its square-root reference mass times a second-moment
factor. The exceptional sign probability is paid once by screened_union. -/
theorem screen_integral [Fintype R] {m : ℕ} (ht : Interior M b r m L)
    (hgrid : 200*(∑ v, (r v:ℝ)) ≤ D) (hp : 0 < n) (hw : n ≤ velocity r F)
    (hb : 1 ≤ e) {x δ : ℝ} (h : Profile M r 0 x (fun _ => false))
    (hc : |2*(m:ℝ)/D| ≤ 49/50) (hd : |δ| ≤ 1/200)
    {g : ℕ} {T : Finset ℕ} {S : ℕ → ℕ} (hs : Schedule D L j g T S n e x δ)
    (W : V × R → ℝ) (hn : ∀ i ∈ pairs M F, 0 ≤ W i)
    (ha : ∀ i ∈ pairs M F, ∀ k ∈ T,
      pairWeight F (M.edge i.2) D r x (S k) (S k+1+j*g) (k+1) ≤ W i)
    (hz : Sign.Full B σ z) (P : X → Prop) (index : V × R → I)
    (hi : ∀ i ∈ pairs M F, B (index i) = biasPair F (M.edge i.2) M.fresh (2*(m:ℝ)/D)) :
    testPr M b r m L σ.μ z P (watched M F L j g T S) * n^2 ≤
      tracePrice n e * ∑ i ∈ pairs M F, (r i.1:ℝ)*(W i*screenError σ P δ (index i)) := by
  let N a := reseed M b r m (z a)
  let U := watched M F L j g T S
  let Y (i : V × R) a := screenWeight F (M.edge (Prod.snd i)) M.fresh (2*(m:ℝ)/D) δ (z a)
  have hcst (a) : trialPr (N a) L U * n^2 ≤ tracePrice n e *
      ∑ i ∈ pairs M F, (r i.1:ℝ)*(W i*Y i a) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      (tilt_integral (N a) F (Interior.adjust_band M ht _) ht.fresh hgrid hp hw hb
        (Interior.profile M ht h _) hc hs W hn ha)
    exact union_bound (I:=T) (Q:=fun k y => detected (N a) F L (S k) j g
      (Sign.readout L (N a).time y)) (fun _ hh => hh)
  have h₁ (a) : trialPr (N a) L U * bit (P a)*n^2 ≤ tracePrice n e *
      ∑ i ∈ pairs M F, (r i.1:ℝ)*(W i*(Y i a*bit (P a))) := by
    refine le_trans (le_of_eq (mul_right_comm _ _ _)) ?_
    refine (mul_le_mul_of_nonneg_right (hcst a) (bit_nn _)).trans_eq ?_
    simp only [mul_assoc,sum_mul]
  have he := σ.μ.mono h₁
  rw [Law.mul',Law.mul,Law.sum] at he
  refine he.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i hmem => ?_) (trace_nn hp e))
  rw [Law.mul,Law.mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mean_screen F hz P _ _ _ hc hd (hi i hmem)) (hn i hmem)) (Nat.cast_nonneg _)

end Barrier.Rows
