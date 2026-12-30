import Barrier.Cell
import Barrier.CutControl

noncomputable section
namespace Barrier.Base
variable {X Y : Type} [Fintype X] [Fintype Y]
    (p : Base X) (q : Law Y)

def mean (P : X → ℕ) (f : X → Y → ℝ) (x : X) (y : Y) :=
  (p.part P x).avg fun u => f u y
def res (P : X → ℕ) (f : X → Y → ℝ) (x : X) (y : Y) :=
  f x y - p.mean P f x y
def norm (f : X → Y → ℝ) := p.law.avg fun x => q.avg fun y => f x y^2
def loss (P : X → ℕ) (f : X → Y → ℝ) := p.norm q (p.res P f)
def inner (f g : X → Y → ℝ) := p.law.avg fun x => q.avg fun y => f x y * g x y

variable (P : X → ℕ) (f : X → Y → ℝ)

theorem norm_nn : 0 ≤ p.norm q f :=
  Law.nonneg _ fun _ => Law.nonneg _ fun _ => sq_nonneg _

theorem norm_one (hf : ∀ x y, |f x y| ≤ 1) : p.norm q f ≤ 1 := by
  have h (x y) : f x y ^ 2 ≤ 1 := by nlinarith [hf x y,sq_abs (f x y),abs_nonneg (f x y)]
  exact (p.law.mono (fun x => (q.mono (h x)).trans_eq (q.const _))).trans_eq (p.law.const _)

theorem inner_sq (g) : p.inner q f g ^ 2 ≤ p.norm q f * p.norm q g := by
  exact p.law.cs _ _ _ (fun _ => q.nonneg fun _ => sq_nonneg _)
    (fun _ => q.nonneg fun _ => sq_nonneg _) fun x =>
    q.cs _ _ _ (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) fun _ => (mul_pow _ _ _).le

omit [Fintype Y] in
theorem measurable {Q : X → ℕ} (h : Refines P Q) (y) : Meas Q (fun x => p.mean P f x y) :=
  fun _ _ he => by simp only [mean,same p P (h _ _ he)]

theorem inner_project (g) (hg : ∀ y, Meas P (fun x => g x y)) :
    p.inner q (p.mean P f) g = p.inner q f g := by
  unfold inner
  rw [Law.commute p.law q, Law.commute p.law q]
  congr 1
  funext y
  exact p.project P (fun x => f x y) (fun x => g x y) (hg y)

theorem subtract_norm (g) :
    p.norm q (fun x y => f x y - g x y) =
      p.norm q f - 2*p.inner q f g + p.norm q g := by
  simp only [norm,inner,sub_sq,mul_assoc,Law.add,Law.sub,Law.mul]

theorem energy (P : X → ℕ) : p.loss q P f = p.norm q f - p.norm q (p.mean P f) := by
  have h := p.inner_project q P f (p.mean P f) (p.measurable P f (self_refines P))
  have he : p.inner q (p.mean P f) (p.mean P f) = p.norm q (p.mean P f) := by
    simp only [inner,norm,sq]
  unfold loss res
  rw [subtract_norm]
  linarith

theorem difference {Q : X → ℕ} (h : Refines P Q) :
    p.norm q (fun x y => p.mean Q f x y - p.mean P f x y) =
      p.loss q P f - p.loss q Q f := by
  have hh := p.inner_project q Q f (p.mean P f) (p.measurable P f h)
  rw [subtract_norm,hh,energy,energy]
  have h' := p.energy q f P
  unfold loss res at h'
  rw [subtract_norm] at h'
  linarith

theorem decrease {Q : X → ℕ} (h : Refines P Q) : p.loss q Q f ≤ p.loss q P f :=
  sub_nonneg.mp ((p.norm_nn q _).trans_eq (p.difference q P f h))

end Barrier.Base
