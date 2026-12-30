import Barrier.Refine

noncomputable section
namespace Barrier
open Real
namespace Channel
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
def space (p : Channel Z X) : Base X := ⟨p.base,p.pos⟩
variable (μ : Law Z) (p : Channel Z X) (q : Channel Z Y)

def clipped (M : ℝ) (x : X) (y : Y) := min ((p.tensor q).density μ (x,y) / M) 1

theorem clip_range {M} (hM : 0 < M) (x y) :
    0 ≤ clipped μ p q M x y ∧ clipped μ p q M x y ≤ 1 :=
  ⟨le_min (div_nonneg (density_nn _ _ _) hM.le) zero_le_one, min_le_right _ _⟩

theorem clip_loss {M} (hM : 0 < M) (P : X → ℕ) :
    M * p.space.loss q.base P (clipped μ p q M) ≤
      Pack.actual μ p q (p.space.res P (clipped μ p q M)) := by
  let f := clipped μ p q M
  let g := p.space.res P f
  have he : Pack.actual μ p q g = p.base.avg (fun x => q.base.avg
      (fun y => (p.tensor q).density μ (x,y)*g x y)) := by
    have h := (p.tensor q).density_change μ (fun z => g z.1 z.2)
    simp only [tensor_sample,Law.pair_avg] at h
    rw [show (p.tensor q).base = p.base.pair q.base from rfl,Law.pair_avg] at h
    exact h
  rw [he,Base.residual_inner,Base.inner,← Law.mul]
  refine p.base.mono fun x => ?_
  rw [← Law.mul]
  refine q.base.mono fun y => ?_
  change M * (g x y * f x y) ≤ _ * g x y
  have hm := p.space.mean_range P f (clip_range μ p q hM) x y
  rcases le_total ((p.tensor q).density μ (x,y)/M) 1 with h|h
  · have hf : f x y = (p.tensor q).density μ (x,y)/M := min_eq_left h
    rw [hf]
    exact le_of_eq (by field_simp)
  · have hf : f x y = 1 := min_eq_right h
    have hg : 0 ≤ g x y := sub_nonneg.mpr (hm.2.trans_eq hf.symm)
    rw [hf,mul_one]
    exact mul_le_mul_of_nonneg_right (by simpa using (le_div_iff₀ hM).mp h) hg

/-- A partition of the first axis approximates the clipped density in
squared norm. Its size is uniform over both ground types. Refinement is
allowed so that one partition can serve many orders. -/
theorem compact_axis (s : ℕ) {a K ε M : ℝ}
    (ha : 0 < a) (hK : 0 < K) (he : 0 < ε) (hM : 0 < M) :
    ∃ B : ℕ, 0 < B ∧ ∀ {Z X Y : Type} [Fintype X] [Fintype Y] [Fintype Z]
      (μ : Law Z) (p : Channel Z X) (q : Channel Z Y),
      (∀ z, q.energy z = p.energy z ^ s) →
      (μ.pair μ).avg (fun z => exp (3*a*p.energy z)) ≤ K →
      ∀ (P : X → ℕ) (N : ℕ), (∀ x, P x < N) →
      ∃ Q : X → ℕ, (∀ x, Q x < B*N) ∧ Base.Refines P Q ∧
        p.space.loss q.base Q (clipped μ p q M) ≤ ε := by
  obtain ⟨ζ,hz,h⟩ := Pack.cut_control s ha hK (mul_pos hM he)
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ζ^2)
  refine ⟨2^n,by positivity,?_⟩
  intro Z X Y _ _ _ μ p q hq hm P N hN
  let f := clipped μ p q M
  have hf := clip_range μ p q hM
  obtain ⟨Q,hQ,hr,hc⟩ := p.space.regular q.base P f hz ((div_lt_iff₀ (by positivity)).mp hn)
    hN (fun x y => (abs_of_nonneg (hf x y).1).trans_le (hf x y).2)
  refine ⟨Q,hQ,hr,le_of_mul_le_mul_left ((clip_loss μ p q hM Q).trans
    (h μ p q _ hq hm ?_ hc).le) hM⟩
  intro x y
  have hx := p.space.mean_range Q f hf x y
  have hy : 0 ≤ f x y ∧ f x y ≤ 1 := hf x y
  change |f x y - p.space.mean Q f x y| ≤ _
  rw [abs_le]; constructor <;> linarith

end Channel
end Barrier
