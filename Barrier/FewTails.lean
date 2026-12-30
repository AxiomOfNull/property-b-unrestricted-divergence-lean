import Barrier.KeyCharge
import Barrier.ChoosePack

noncomputable section
namespace Barrier.ShortCut
open Finset ErdosAsymptotic.Grid Real Plant
open scoped Classical
variable {V I C : Type} [DecidableEq V] [Fintype V] [Fintype C]

open Rows
variable {D L t s : ℕ} [NeZero D] (M : System V (Fin D) I) {a n : ℝ}

variable (r : V → ℕ) (F : Finset V) {d L₀ : ℝ}

def tails (t : ℕ) (x : V → Fin D) := F.filter fun v => tailReady M F t v x

def excess (n a : ℝ) := 16*a*n ≤ velocity r (F \ M.fresh)
def toll (a L₀ d : ℝ) (P : Prop) := 20*a*L₀^2 + bit P * (2*L₀^2+1/d)

def warning (s t : ℕ) (d n : ℝ) (x : V → Fin D) :=
  above M F s x ∧ (d*n ≤ velocity r (tails M F t x) ∨
    double M F (tails M F t x) s t x)

theorem tails_sub (x : V → Fin D) : tails M F t x ⊆ F := filter_subset _ _

theorem few_tails (hf : ∀ v ∈ M.fresh, r v = 1) {x : V → Fin D}
    (hc : ¬ crowd M F t a n x) (he : ¬ excess M r F n a) :
    velocity r (tails M F t x) ≤ 20*a*n := by
  let Z := tails M F t x
  let B := Z ∩ M.fresh
  have hi : B ⊆ Z := inter_subset_left
  have hz : velocity r (Z \ B) ≤ velocity r (F \ M.fresh) := by
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.cast_nonneg _
    intro v hv
    obtain ⟨hh,hu⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨tails_sub M F x hh, fun hv' => hu (mem_inter.mpr ⟨hh,hv'⟩)⟩
  have eq : B = (Rows.labels M F).filter (fun v => tailReady M F t v x) := by
    ext; simp [B,Z,tails,Rows.labels,and_assoc,and_comm,and_left_comm]
  have hb : velocity r B = count (Rows.labels M F) (tailReady M F t) x := by
    unfold velocity
    rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (fun v hv => by rw [hf v (mem_inter.mp hv).2,Nat.cast_one])]
    rw [eq,sum_filter]
    exact sum_congr rfl fun v _ => by split <;> [exact (bit_pos (by assumption)).symm;exact (bit_neg (by assumption)).symm]
  have h₀ : velocity r (Z \ B) + velocity r B = velocity r Z := sum_sdiff hi
  unfold crowd at hc
  unfold excess at he
  change velocity r Z ≤ _
  linarith only [hc,he,h₀,hb,hz]

end Barrier.ShortCut
