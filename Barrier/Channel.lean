import Barrier.SyncBound

noncomputable section
namespace Barrier
open Finset

/-- Conditional densities relative to a common reference probability. -/
structure Channel (X T : Type*) [Fintype T] where
  base : Law T
  pos : ∀ t, 0 < base.p t
  g : X → T → ℝ
  nn : ∀ x t, 0 ≤ g x t
  norm : ∀ x, base.avg (g x) = 1

namespace Channel
variable {X T U : Type*} [Fintype T] [Fintype U] (q : Channel X T)

def sample (x : X) : Law T where
  p t := q.base.p t * q.g x t
  nn _t := mul_nonneg (q.base.nn _) (q.nn _ _)
  unit := q.norm _

theorem change (x : X) (f : T → ℝ) :
    (q.sample x).avg f = q.base.avg (fun t => q.g x t * f t) := by
  simp only [Law.avg,sample,mul_assoc]

def energy (z : X × X) := q.base.avg (fun t => q.g z.1 t * q.g z.2 t)
theorem en_nn (z : X × X) : 0 ≤ q.energy z :=
  q.base.nonneg fun _ => mul_nonneg (q.nn _ _) (q.nn _ _)

theorem overlap (x y) : Law.overlap (q.sample x) (q.sample y) q.base.p = q.energy (x,y) := by
  unfold Law.overlap energy Law.avg
  refine sum_congr rfl fun t _ => ?_
  simp only [sample]
  field_simp [(q.pos t).ne']

def tensor (r : Channel X U) : Channel X (T × U) where
  base := q.base.pair r.base
  pos t := mul_pos (q.pos _) (r.pos _)
  g x t := q.g x t.1 * r.g x t.2
  nn x t := mul_nonneg (q.nn _ _) (r.nn _ _)
  norm x := by simp only [Law.pair_avg,Law.mul,norm,mul_one]

theorem tensor_sample (r : Channel X U) (x : X) :
    (q.tensor r).sample x = (q.sample x).pair (r.sample x) := by
  suffices h : ∀ (s t : Law (T × U)), s.p = t.p → s = t by
    apply h
    funext t
    exact mul_mul_mul_comm _ _ _ _
  rintro ⟨a,_,_⟩ ⟨b,_,_⟩ h
  change a = b at h
  subst b
  rfl

theorem tensor_energy (r : Channel X U) (z) :
    (q.tensor r).energy z = q.energy z * r.energy z := by
  simp only [tensor,energy,Law.pair_avg]
  simp_rw [mul_mul_mul_comm (q.g z.1 _) (r.g z.1 _) (q.g z.2 _) (r.g z.2 _)]
  simp only [Law.mul,Law.mul']

def power (s : ℕ) : Channel X (Fin s → T) where
  base := q.base.iid _
  pos w := by simp only [Law.iid, Law.word]; apply prod_pos; exact fun i _ => q.pos (w i)
  g x w := ∏ i, q.g x (w i)
  nn x w := prod_nonneg fun _ _ => q.nn _ _
  norm x := by
    rw [Law.iid_prod _ (fun (_ : Fin s) t => q.g x t)]
    simp [norm]

theorem power_energy (s : ℕ) (z) : (q.power s).energy z = q.energy z ^ s := by
  simp only [power,energy,← prod_mul_distrib]
  rw [Law.iid_prod _ (fun (_ : Fin s) t => q.g z.1 t * q.g z.2 t)]
  simp

variable [Fintype X] (μ : Law X)
def density (t : T) := μ.avg (fun x => q.g x t)
theorem density_nn (t : T) : 0 ≤ q.density μ t := μ.nonneg fun _ => q.nn _ _
theorem density_change (f : T → ℝ) :
    μ.avg (fun x => (q.sample x).avg f) = q.base.avg (fun t => q.density μ t * f t) := by
  simp only [change]
  rw [Law.commute μ q.base (fun x t => q.g x t * f t)]
  simp only [Law.mul',density]

theorem density_sq :
    q.base.avg (fun t => q.density μ t ^ 2) = (μ.pair μ).avg q.energy := by
  rw [Law.pair_avg]
  unfold energy
  simp_rw [Law.commute μ q.base (fun y t => q.g _ t * q.g y t),Law.mul]
  rw [Law.commute μ q.base (fun x t => q.g x t * μ.avg (fun y => q.g y t))]
  simp only [Law.mul',density,sq]

end Channel
end Barrier
