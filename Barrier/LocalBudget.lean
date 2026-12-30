import Barrier.Gather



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

variable {J : Type} {r b₀ : V → ℕ} {m : ℕ}
    {A₁ X : Type} [Fintype X] {B : A₁ → V → ℝ}
    {σ : Sign.Screen A₁ X (Sign.kernel B univ)} {z : X → V → Bool}

namespace Stage
variable (Y : Stage V I) (M) (r : V → ℕ) (α n : ℝ)

def localCost (L : ℕ) (e n₀ : ℝ) (W : V × I → ℝ) :=
  let U := Y.localSystem M r α n
  let Z := Y.localFrame M r α n
  (0 < n₀ ∧ n₀ ≤ velocity r Y.F ∧ 1 ≤ e) ∧
  (∀ k ∈ Y.stops, (Z k).Valid L ∧ (Z k).w = k+1 ∧
    100*width (Z k).d (Z k).w*n₀ ≤ e*D) ∧
  (∀ i ∈ pairs U Y.F, 0 ≤ W i) ∧
  (∀ i ∈ pairs U Y.F, ∀ k ∈ Y.stops, (Z k).cost U Y.F r *
    exterior U (k+1) (resid U Y.F i) * D ≤ W i)

def localBound (e n₀ : ℝ) (W : V × I → ℝ) :=
  tracePrice n₀ e * (∑ i ∈ pairs (Y.localSystem M r α n) Y.F, (r i.1:ℝ)*W i) / n₀^2

theorem local_paid (ht : Band M b₀ r L) (hgrid : 200*(∑ v, (r v:ℝ)) ≤ D)
    {e n₀ : ℝ} {W : V × I → ℝ} (h : Y.localCost M r α n L e n₀ W) :
    pr (Y.localLoss M r α n) ≤ Y.localBound M r α n e n₀ W := by
  let U := Y.localSystem M r α n
  let Z := Y.localFrame M r α n
  have ht' : Band U b₀ r L := by
    unfold U localSystem; split
    · exact ht
    exact ⟨ht.rule,ht.speed,ht.lower,ht.upper⟩
  obtain ⟨⟨hp,hw,hb⟩,hz,hn,hc⟩ := h
  rw [localBound,le_div_iff₀ (sq_pos_of_pos hp)]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg n₀))
    (contact_integral U Y.F ht' hgrid hp hw hp zero_le_one hb (by simp) Y.stops Z
      (-(n₀/e)) ?_ W hn hc)
  · exact union_bound (I:=Y.stops) (Q:=fun k => (Z k).event U Y.F r) (fun x h => h)
  intro k hk
  obtain ⟨hv,he,hd⟩ := hz k hk
  refine ⟨hv,he,hd,basic_rate U Y.F ht' ?_ _ _ hv.2.1⟩
  intro i _
  rw [neg_add_cancel];unfold velocity;positivity

def signCost (L : ℕ) (e n₀ x δ : ℝ) (W : V × I → ℝ) :=
  (0 < n₀ ∧ n₀ ≤ velocity r Y.F ∧ 1 ≤ e) ∧
  Schedule D L Y.j Y.g Y.stops Y.start n₀ e x δ ∧
  (∀ i ∈ pairs (Y.rejected M) Y.F, 0 ≤ W i) ∧
  (∀ i ∈ pairs (Y.rejected M) Y.F, ∀ k ∈ Y.stops,
    pairWeight Y.F (M.edge i.2) D r x (Y.start k) (Y.start k+1+Y.j*Y.g) (k+1) ≤ W i)

def signBound (e n₀ : ℝ) (W : V × I → ℝ)
    (σ : Sign.Screen A₁ X (Sign.kernel B univ)) (P : X → Prop) (δ : ℝ) (ix : V × I → A₁) :=
  tracePrice n₀ e * (∑ i ∈ pairs (Y.rejected M) Y.F,
    (r i.1:ℝ)*(W i * screenError σ P δ (ix i))) / n₀^2

theorem sign_paid (ht : Interior M b₀ r m L) (hgrid : 200*(∑ v, (r v:ℝ)) ≤ D)
    {x e n₀ δ : ℝ} (h : Profile M r 0 x (fun _ => false))
    (hc : |2*(m:ℝ)/D| ≤ 49/50) (hd : |δ| ≤ 1/200)
    {W : V × I → ℝ} (ha : Y.signCost M r L e n₀ x δ W)
    (hz : Sign.Full B σ z) (P : X → Prop) (ix : V × I → A₁)
    (hi : ∀ i ∈ pairs (Y.rejected M) Y.F, B (ix i) = biasPair Y.F (M.edge i.2) M.fresh (2*(m:ℝ)/D)) :
    testPr M b₀ r m L σ.μ z P (Y.badTest M L) ≤ Y.signBound M r e n₀ W σ P δ ix := by
  obtain ⟨⟨hp,hw,hb⟩,hs,hn,he⟩ := ha
  rw [signBound,le_div_iff₀ (sq_pos_of_pos hp)]
  exact screen_integral (Y.rejected M) Y.F (b:=b₀) (m:=m) ⟨ht.law,ht.speed,ht.fresh,ht.lo,ht.hi⟩ hgrid hp hw hb h hc hd hs W hn he hz P ix hi

end Stage
end Barrier.Arena
