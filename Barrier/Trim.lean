import Barrier.Projection

noncomputable section
namespace Barrier.Matrix
open ErdosAsymptotic.Grid
variable {A V X : Type*} [Fintype A] [Fintype V] [Fintype X]
    (μ : Law X) (p : Channel X A) (q : Channel X V)

abbrev two := (p.tensor q).tensor q
abbrev three := (two p q).tensor q
abbrev D₂ (A V : Type) := (A × V) × V
abbrev D₃ (A V : Type) := ((A × V) × V) × V

def full (a : A) (b c v : V) := (three p q).density μ (((a,b),c),v)

theorem rotate (a b c v) : full μ p q a b c v = full μ p q a c v b := by
  simp only [full,Channel.density,three,two,Channel.tensor]
  congr 1
  funext x
  ring

variable (D : (A × V) × V → Prop) (L R : ℝ)
def select (a : A) (b c : V) := D ((a,b),c) ∧ slice μ (two p q) q ((a,b),c) ≤ R

def keep (a : A) (b c v : V) := L < full μ p q a b c v ∧
    select μ p q D R a b c ∧ select μ p q D R a c v ∧ select μ p q D R a v b

def trimmed (a b c v) := bit (keep μ p q D L R a b c v) * full μ p q a b c v

theorem cycle (a b c v) :
    trimmed μ p q D L R a b c v = trimmed μ p q D L R a c v b := by
  have e : keep μ p q D L R a b c v = keep μ p q D L R a c v b := by
    unfold keep
    rw [rotate μ p q a b c v]
    exact propext ⟨fun h => ⟨h.1,h.2.2.1,h.2.2.2,h.2.1⟩,
      fun h => ⟨h.1,h.2.2.2,h.2.1,h.2.2.1⟩⟩
  rw [trimmed,trimmed,e,rotate]

theorem trimmed_ok (hR : 0 ≤ R) : Trim (trimmed μ p q D L R) q.base L R := by
  have hs (a b c) : q.base.avg (fun v => trimmed μ p q D L R a b c v ^ 2) ≤ R := by
    by_cases h : select μ p q D R a b c
    · refine (q.base.mono ?_).trans h.2
      intro v
      unfold trimmed
      by_cases hh : keep μ p q D L R a b c v
      · rw [bit_pos hh,one_mul]; exact le_rfl
      · rw [bit_neg hh,zero_mul]; simpa using sq_nonneg ((three p q).density μ (((a,b),c),v))
    · have he (v) : trimmed μ p q D L R a b c v = 0 := by
        rw [trimmed,bit_neg (fun hh => h hh.2.1),zero_mul]
      simpa [he] using hR
  refine ⟨fun _ _ _ _ => mul_nonneg (bit_nn _) ((three p q).density_nn _ _),?_,?_,?_,hs⟩
  · intro a b c v
    unfold trimmed
    by_cases h : keep μ p q D L R a b c v
    · rw [bit_pos h,one_mul,sq]
      exact mul_le_mul_of_nonneg_right h.1.le ((three p q).density_nn _ _)
    · simp [bit_neg h]
  · intro a c v
    simp_rw [cycle μ p q D L R a _ c v]
    exact hs _ _ _
  · intro a b v
    simp_rw [← cycle μ p q D L R a v b _]
    exact hs _ _ _

theorem signal_eq (f : A → V → V → V → ℝ) :
    signal μ p q f = p.base.avg (fun a => q.base.avg (fun b => q.base.avg (fun c =>
      q.base.avg (fun v => f a b c v * full μ p q a b c v)))) := by
  let F (z : ((A × V) × V) × V) := f z.1.1.1 z.1.1.2 z.1.2 z.2
  have h := (three p q).density_change μ F
  simp only [three,two,Channel.tensor_sample,Law.pair_avg,F] at h
  rw [show (((p.tensor q).tensor q).tensor q).base =
      ((p.base.pair q.base).pair q.base).pair q.base by rfl] at h
  simp only [Law.pair_avg] at h
  simp_rw [Channel.change q _ (f _ _ _),mul_comm (q.g _ _) (f _ _ _ _),
    mul_comm (((p.tensor q).tensor q).tensor q |>.density μ _) (f _ _ _ _)] at h
  exact h

end Barrier.Matrix
