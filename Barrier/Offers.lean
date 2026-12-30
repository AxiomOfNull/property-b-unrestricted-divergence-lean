import Barrier.Rows

noncomputable section
namespace Barrier.Rows
open Finset ErdosAsymptotic.Grid
variable {V U R : Type*} [DecidableEq V] (M : System V U R)

/-- No outcome beyond the exposed history is tested in the definition of
a one-point completion. The exterior finishing point can serve many labels. -/
def Completes (F : Finset V) (i : ℕ) (x : V → U) (v z : V) :=
  z ∉ F ∧ i < M.time z (x z) ∧
    ∃ e ∈ M.rows, contact M F v e ∧ z ∈ M.edge e ∧
      ∀ u ∈ M.edge e, u ∉ F → u ≠ z → arrived M i x u

def fiber (F : Finset V) (i : ℕ) (x : V → U) := past (fun v => v ∉ F) (reveal M) i x

omit [DecidableEq V] in
theorem keep {F : Finset V} {i w : ℕ} {x y : V → U}
    (hc : box (fiber M F i x) y) (hi : i ≤ w) {z} (hz : z ∉ F)
    (hx : arrived M i x z) : arrived M w y z := by
  have he := hc z hz
  change min (M.time z (y z)) (i+1) = min (M.time z (x z)) (i+1) at he
  unfold arrived at *
  omega

theorem early {F : Finset V} {i w : ℕ} {x y : V → U} {v : V}
    (hc : box (fiber M F i x) y) (hi : i ≤ w) (hx : tailReady M F i v x) :
    tailReady M F w v y := by
  obtain ⟨e,he,hd,h⟩ := hx
  exact ⟨e,he,hd,fun u hu hF => keep M hc hi hF (h u hu hF)⟩

theorem late {F : Finset V} {i w : ℕ} {x y : V → U} {v z : V}
    (hc : box (fiber M F i x) y) (hi : i ≤ w) (hc' : Completes M F i x v z)
    (hz : arrived M w y z) : tailReady M F w v y := by
  obtain ⟨_,_,e,he,hd,_,h⟩ := hc'
  refine ⟨e,he,hd,fun u hu hF => ?_⟩
  by_cases hh : u = z
  · exact hh.symm ▸ hz
  · exact keep M hc hi hF (h u hu hF hh)

variable [Fintype V] [Fintype U] [Nonempty U]

def chance (F : Finset V) (i w : ℕ) (x : V → U) (z : V) :=
  probAt (fiber M F i x) z (fun u => M.time z u ≤ w)

def Offers (F : Finset V) (i w : ℕ) (x : V → U) (v : V) (b : ℝ) :=
  b ≤ 1 ∧ (tailReady M F i v x ∨ ∃ Z : Finset V,
    (∀ z ∈ Z, Completes M F i x v z) ∧ b ≤ ∑ z ∈ Z, chance M F i w x z)

def Rich (F : Finset V) (i w : ℕ) (a n : ℝ) (x : V → U) :=
  ∃ b : V → ℝ, 4*a*n ≤ ∑ v ∈ labels M F, b v ∧
    ∀ v ∈ labels M F, Offers M F i w x v (b v)

theorem offer_bound {F : Finset V} {i w : ℕ} {x : V → U} {v : V} {b : ℝ}
    (hi : i ≤ w) (h : Offers M F i w x v b) :
    b/2 * pr (box (fiber M F i x)) ≤
    pr (fun y => box (fiber M F i x) y ∧ tailReady M F w v y) := by
  obtain ⟨hb,h|⟨Z,hz,hb'⟩⟩ := h
  · exact (mul_le_of_le_one_left (pr_nn _) (by linarith : b/2 ≤ 1)).trans
      (pr_mono fun _ hy => ⟨hy,early M hy hi h⟩)
  · refine le_trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_min hb hb') (by norm_num : (0:ℝ) ≤ 2)) (pr_nn _)) ?_
    refine (box_hit _ (fun z u => M.time z u ≤ w) Z).trans (pr_mono ?_)
    rintro y ⟨hc,z,hz',ht⟩
    exact ⟨hc,late M hc hi (hz z hz') ht⟩

theorem active_of_rich {F : Finset V} {i w : ℕ} {a n : ℝ} {x : V → U}
    (s : ℕ) (hi : i ≤ w) (h : Rich M F i w a n x) :
    (trial M F s i w).active (reveal M) a n x := by
  obtain ⟨b,hb,ho⟩ := h
  have he (y) : part (fun v => v ∉ F) (reveal M) i y =
      part (fun v => v ∉ F) (reveal M) i x ↔ box (fiber M F i x) y :=
    (past_eq _ _ _ _ _).symm
  simp only [Test.active,trial,he]
  have hsum : 2*a*n ≤ ∑ v ∈ labels M F, b v/2 := by
    simp only [div_eq_mul_inv,← sum_mul]
    linarith only [hb]
  refine (mul_le_mul_of_nonneg_right hsum (pr_nn _)).trans ?_
  rw [sum_mul]
  exact sum_le_sum fun v hv => offer_bound M hi (ho v hv)

end Barrier.Rows
