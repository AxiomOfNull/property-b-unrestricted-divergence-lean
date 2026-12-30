import Barrier.Trim

noncomputable section
namespace Barrier.Matrix
open ErdosAsymptotic.Grid
variable {V A X : Type*} [Fintype A] [Fintype V] [Fintype X]
    (μ : Law X) (p : Channel X A) (q : Channel X V)

omit [Fintype X] in
theorem cycle_avg (f : A → V → V → V → ℝ) :
    p.base.avg (fun a => q.base.avg (fun b => q.base.avg (fun c => q.base.avg
      (fun v => f a c v b)))) =
    p.base.avg (fun a => q.base.avg (fun b => q.base.avg (fun c => q.base.avg
      (fun v => f a b c v)))) := by
  congr 1
  funext a
  rw [Law.commute q.base q.base (fun b c => q.base.avg (fun v => f a c v b))]
  congr 1
  funext c
  exact Law.commute q.base q.base (fun b v => f a c v b)

variable (D : (A × V) × V → Prop) (G : ((A × V) × V) × V → Prop) (L R : ℝ)

theorem trim_cost (hg : ∀ a b c v, G (((a,b),c),v) → D ((a,b),c) ∧ D ((a,c),v) ∧ D ((a,v),b)) :
    tail μ (three p q) G L ≤ signal μ p q (trimmed μ p q D L R) +
      3 * squared μ (three p q) (fun t => dropSet μ (two p q) q D R t.1) := by
  let d a b c v := bit (dropSet μ (two p q) q D R ((a,b),c)) * full μ p q a b c v ^ 2
  have h (a b c v) :
      bit (G (((a,b),c),v) ∧ L < full μ p q a b c v) * full μ p q a b c v ^ 2 ≤
      trimmed μ p q D L R a b c v * full μ p q a b c v +
      (d a b c v + d a c v b + d a v b c) := by
    unfold d trimmed
    rw [← rotate μ p q a c v b,← rotate μ p q a b c v,mul_assoc,← sq,← add_mul,← add_mul,← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    by_cases hh : G (((a,b),c),v) ∧ L < full μ p q a b c v
    · have hg' := hg a b c v hh.1
      rw [bit_pos hh]
      have hh' : keep μ p q D L R a b c v ∨ dropSet μ (two p q) q D R ((a,b),c) ∨
          dropSet μ (two p q) q D R ((a,c),v) ∨ dropSet μ (two p q) q D R ((a,v),b) := by
        by_cases hb : slice μ (two p q) q ((a,b),c) ≤ R
        · by_cases hc : slice μ (two p q) q ((a,c),v) ≤ R
          · by_cases hv : slice μ (two p q) q ((a,v),b) ≤ R
            · exact .inl ⟨hh.2,⟨hg'.1,hb⟩,⟨hg'.2.1,hc⟩,⟨hg'.2.2,hv⟩⟩
            exact .inr (.inr (.inr ⟨hg'.2.2,lt_of_not_ge hv⟩))
          exact .inr (.inr (.inl ⟨hg'.2.1,lt_of_not_ge hc⟩))
        exact .inr (.inl ⟨hg'.1,lt_of_not_ge hb⟩)
      rcases hh' with e|e|e|e <;> rw [bit_pos e] <;> unfold bit <;> split_ifs <;> norm_num
    · rw [bit_neg hh]
      exact add_nonneg (bit_nn _) (add_nonneg (add_nonneg (bit_nn _) (bit_nn _)) (bit_nn _))
  have hr := p.base.mono fun a => q.base.mono fun b => q.base.mono fun c => q.base.mono (h a b c)
  simp only [Law.add] at hr
  rw [cycle_avg p q (fun a b c v => d a c v b),cycle_avg p q d] at hr
  rw [signal_eq]
  unfold tail squared
  rw [show (three p q).base = ((p.base.pair q.base).pair q.base).pair q.base from rfl]
  simp only [Law.pair_avg]
  refine hr.trans_eq ?_
  unfold d full
  ring

end Barrier.Matrix
