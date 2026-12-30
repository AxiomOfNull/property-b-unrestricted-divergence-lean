import Barrier.OffDiagonal

noncomputable section
namespace Barrier.Matrix
open Finset Real
variable {A V X : Type*} [Fintype A] [Fintype V] [Fintype X]
    (μ : Law X) (p : Channel X A) (q : Channel X V)

theorem record_budget (s k : ℕ) (h : ∀ z, p.energy z = q.energy z ^ s)
    {a K : ℝ} (ha : 0 < a) (hK : 0 < K)
    (hm : (μ.pair μ).avg (fun z => exp (3*a*q.energy z)) ≤ K) :
    (μ.sync (record p q k)).avg (fun z => q.energy z.2) ≤ Law.syncLimit a K 1 (s+k+k) := by
  let b (z : Space A V k) := p.base.p z.1 *
    (Law.word (Fin k) q.base.p z.2.1 * Law.word (Fin k) q.base.p z.2.2)
  have hb (v : Fin k → V) : 0 < Law.word (Fin k) q.base.p v :=
    prod_pos fun i _ => q.pos _
  refine μ.sync_limit _ q.energy _ b (fun z => mul_pos (p.pos _) (mul_pos (hb _) (hb _)))
    ha hK one_pos q.en_nn hm ?_ ?_
  · simp only [b,Fintype.sum_prod_type,← mul_sum,Law.word_sum,Law.unit,
      one_pow,mul_one,le_refl]
  · intro x y
    unfold b record
    rw [Law.overlap_pair _ _ _ _ p.base.p (fun w : (Fin k → V) × (Fin k → V) => Law.word (Fin k) q.base.p w.1 * Law.word (Fin k) q.base.p w.2),
      Law.overlap_pair _ _ _ _ (Law.word (Fin k) q.base.p) (Law.word (Fin k) q.base.p)]
    simp only [Law.overlap_iid,Channel.overlap,h,Fintype.card_fin]
    rw [← mul_assoc,← pow_add,← pow_add]
    exact pow_le_pow_left₀ (q.en_nn _) (by linarith) _

theorem predict_bound (s k : ℕ) (h : ∀ z, p.energy z = q.energy z ^ s)
    {a K : ℝ} (ha : 0 < a) (hK : 0 < K)
    (hm : (μ.pair μ).avg (fun z => exp (3*a*q.energy z)) ≤ K)
    (f : A → V → V → V → ℝ) {c L R U B : ℝ}
    (ht : Trim f q.base L R) (hL : 0 < L) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (h₃ : (μ.pair μ).avg (fun z => q.energy z^(s+3)) ≤ U)
    (h₄ : (μ.pair μ).avg (fun z => q.energy z^(s+4)) ≤ U)
    (hL' : U * (R*(R/L)^2) ≤ B^2)
    (hc : 0 ≤ c) (hs : c ≤ signal μ p q f) :
    ((k:ℝ)^2*c)^2 ≤ (k:ℝ)^2*(R+(k:ℝ)^2*B) * Law.syncLimit a K 1 (s+k+k) := by
  have h₃' : (μ.pair μ).avg (fun z => p.energy z * q.energy z^3) ≤ U := by
    simpa only [h,← pow_add] using h₃
  have h₄' : (μ.pair μ).avg (fun z => p.energy z * q.energy z^4) ≤ U := by
    simpa only [h,← pow_add] using h₄
  have hb := many_cost μ q (record p q k) (predict f) hc hR hB
    (record_budget μ p q s k h ha hK hm)
    (fun i => hs.trans_eq (one μ p q f i).symm)
    (fun i => diag μ p q f i ht.last)
    (fun _ _ he => mixed μ p q f ht hL hR he hB h₃' h₄' hL')
  simpa only [Idx,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,sq] using hb

end Barrier.Matrix
