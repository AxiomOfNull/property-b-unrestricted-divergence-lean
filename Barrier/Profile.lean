import Barrier.ContactIntegral
import Barrier.EnvelopeShift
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

open Sign Real
def prefixProb (s : ℕ) (v : V) := pr (fun z => M.time v z ≤ s)

theorem suffix_eq (s : ℕ) (v : V) : prefixProb M s v + suffix M s v = 1 := by
  simpa [prefixProb,suffix,pr,bit_pos True.intro] using
    pr_split (fun _ : Fin D => True) (fun z => M.time v z ≤ s)

theorem Band.suffix_lower (ht : Band M b r L) (hs : s ≤ L) (v : V) :
    1/100 ≤ Rows.suffix M s v := by
  have hp : prefixProb M s v ≤ 99/100 := (ht.margin hs v).2
  linarith only [hp,suffix_eq M s v]

theorem Band.density_eq (ht : Band M b r L) (hs : s ≤ L) (t : ℕ) (v : V) :
    density M s t v = suffix M s v - 1/4 * pr (fun z => M.time v z ≤ t ∧ s < M.time v z) := by
  have hi : pr (fun z => M.time v z ≤ t ∧ s < M.time v z) ≤ suffix M s v :=
    pr_mono fun _ hu => hu.2
  exact max_eq_right (by linarith only [hi,Band.suffix_lower M ht hs v])

theorem Band.density_le (ht : Band M b r L) (hs : s ≤ L) (t : ℕ) (v : V) :
    density M s t v ≤ suffix M s v := by
  rw [Band.density_eq M ht hs]
  exact sub_le_self _ (mul_nonneg (by norm_num) (pr_nn _))

def Profile (r : V → ℕ) (c x : ℝ) (z : V → Bool) :=
  ∀ v, 2*prefixProb M 0 v = 1+(if v ∈ M.fresh then c else 0)*sign (z v)+x*(r v:ℝ)

theorem Profile.through {c x : ℝ} {z : V → Bool} (h : Profile M r c x z)
    (ht : Band M b r L) (hs : s ≤ L) (v : V) :
    2*prefixProb M s v =
      1+(if v ∈ M.fresh then c else 0)*sign (z v)+(x+2*(s:ℝ)/D)*(r v:ℝ) := by
  have he : prefixProb M s v = prefixProb M 0 v + (r v:ℝ)*(s:ℝ)/D := by
    have h₁ : 100*(b v+r v*s) ≤ 99*D := le_trans (by gcongr) (ht.upper v)
    simp only [prefixProb,ht.rule,Clock.cdf (ht.speed v),Nat.mul_zero,Nat.add_zero,
      min_eq_left (by omega : b v+r v*s ≤ D),min_eq_left (by omega : b v ≤ D),
      Nat.cast_add,Nat.cast_mul,add_div]
  rw [he,mul_add,h]
  ring

end Barrier.Rows
