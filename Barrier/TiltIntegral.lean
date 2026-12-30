import Barrier.WeightPair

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
structure Schedule (D L j g : ℕ) (T : Finset ℕ) (s : ℕ → ℕ) (n e x δ : ℝ) : Prop where
  valid : ∀ k ∈ T, (ordinary (s k) j g).Valid L
  clock : ∀ k ∈ T, (ordinary (s k) j g).w = k+1
  speed : ∀ k ∈ T, 100*width (s k+1-j*g) (k+1)*n ≤ e*D
  span : ∀ k ∈ T, |x+2*(s k:ℝ)/D| ≤ δ

def detected (L s j g : ℕ) := Observed M.edge M.rows F L s j g

theorem tilt_integral [Fintype R] (ht : Band M b r L) (hf : ∀ v ∈ M.fresh, r v = 1)
    (hgrid : 200*(∑ v, (r v:ℝ)) ≤ D) (hp : 0 < n) (hw : n ≤ velocity r F)
    (hb : 1 ≤ e) {x c δ : ℝ} {z : V → Bool} (h : Profile M r c x z)
    (hc : |c| ≤ 49/50)
    {g : ℕ} {T : Finset ℕ} {S : ℕ → ℕ} (hs : Schedule D L j g T S n e x δ)
    (W : V × R → ℝ) (hn : ∀ i ∈ pairs M F, 0 ≤ W i)
    (ha : ∀ i ∈ pairs M F, ∀ k ∈ T,
      pairWeight F (M.edge i.2) D r x (S k) (S k+1+j*g) (k+1) ≤ W i) :
    (∑ k ∈ T, pr (fun y => detected M F L (S k) j g (Sign.readout L M.time y)))*n^2 ≤
      tracePrice n e * ∑ i ∈ pairs M F,
        (r i.1:ℝ)*(W i * screenWeight F (M.edge i.2) M.fresh c δ z) := by
  let Z k := ordinary (S k) j g
  have hw' (k) (hk : k ∈ T) : k+1 ≤ L := (hs.clock k hk) ▸ (hs.valid k hk).2.1
  have hu (k) (hk : k ∈ T) : S k+1+j*g ≤ k+1 :=
    (Nat.le_add_right (S k+1+j*g) g).trans_eq (hs.clock k hk)
  refine le_trans ?_ (contact_integral M F ht hgrid hp hw hp zero_le_one hb (by simp) T Z
    (-(n/e)) ?_ (fun i => W i*screenWeight F (M.edge i.2) M.fresh c δ z)
    (fun i hi => mul_nonneg (hn i hi) (screen_nn _ _ _ hc _ _)) ?_)
  · refine mul_le_mul_of_nonneg_right (sum_le_sum fun k hk => pr_mono fun y hy => ?_) (sq_nonneg _)
    exact observed_event r ((hu k hk).trans (hw' k hk)) hy
  · intro k hk
    refine ⟨hs.valid _ hk,hs.clock _ hk,?_,?_⟩
    · change 100*width _ (ordinary (S k) j g).w*n ≤ _
      rw [hs.clock _ hk];exact hs.speed k hk
    refine basic_rate M F ht ?_ _ _ (hs.valid k hk).2.1
    intro i _
    rw [neg_add_cancel];unfold velocity;positivity
  intro i hi k hk
  exact (Profile.weight M F (j:=j) (g:=g) h ht (by have := hu k hk;omega : S k ≤ k+1)
    (hw' k hk) hf hc i (hs.span k hk)).trans
    (mul_le_mul_of_nonneg_right (ha i hi k hk) (screen_nn _ _ _ hc _ _))

end Barrier.Rows
