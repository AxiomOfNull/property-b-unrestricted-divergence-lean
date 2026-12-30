import Barrier.InitialBoard

noncomputable section
namespace Barrier.Restrict
open Real Finset ErdosAsymptotic.Grid
variable {V I : Type} [DecidableEq V] [Fintype I]

namespace Board
open ErdosAsymptotic

structure Reduced (q : Rates) (s : Board V I) : Prop where
  sound : s.Sound q.n
  light : s.light q
  sparse : s.sparse q
  total_lt : ∀ c, total (s.side q.z c) < 1
  shared : s.penalty q ≤ 160*q.θ
  budget : ∀ c, s.bill q c ≤ 5/2
  few : ∀ c k, rare (s.side q.z c) k ≤ 5/2*exp (25/2-q.a*k/(8*q.θ))

/-- Both signs of each original row use the same restriction. The construction
preserves the obstruction on *all* rows, including width outliers. -/
theorem reduce [Fintype V] {n : ℕ} (q : Rates) (H : Finset (Finset V))
    (hu : Uniform n H) (hn : ¬PropertyB H) (hq : q.n = n)
    (hsize : (H.card:ℝ) * (q.z^2 * (1/2:ℝ)^n) ≤ 1/40) :
    ∃ s : Board V (↥H), s.Reduced q := by
  obtain ⟨S,hx,hs,hp,hm⟩ := initial hu hn hq hsize
  have hr (X : Position q V (↥H)) : 0 ≤ rest q.θ (node q X) X.val.mark := by
    rw [residue];exact add_nonneg (bill_nn X.property.1 true) (bill_nn X.property.1 false)
  obtain ⟨X,hd,hl,hr',hj,hb,hk⟩ := normal_stop (node q) rank done
    (fun x => x.val.mark) q.positive q.small q.point q.fine hr progress S hx hs hp hm
  have hit (c : Bool) : total (X.val.side q.z c) < 1 := by
    cases c
    · exact hr'
    exact hl
  obtain ⟨ha,he⟩ := hd (fun c => (hit c).le)
  refine ⟨X.val,X.property.1,ha,he,hit,hj,?_,?_⟩
  · have hpay : X.val.bill q true + X.val.bill q false ≤ 5/2 := by
      rw [← residue X]
      refine (sub_le_self _ (div_nonneg ?_ (mul_pos (by norm_num) q.positive).le)).trans hb
      exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg ((node q X).pos.nn i) ((node q X).neg.nn j)) (bit_nn _)
    intro c
    cases c
    · exact (le_add_of_nonneg_left (bill_nn X.property.1 true)).trans hpay
    exact (le_add_of_nonneg_right (bill_nn X.property.1 false)).trans hpay
  intro c k
  cases c
  · exact (hk k).2
  exact (hk k).1

end Board
end Barrier.Restrict
