import Barrier.ShortPrice

noncomputable section
namespace Barrier.Triples
open Finset ErdosAsymptotic.Grid Plant
open scoped Classical
variable {V I Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]
namespace Trial
variable (t : Trial V I Ω) {J : Finset I}

theorem weighted_cs (h : t.Bounds) (J : Finset I) (f : I → ℝ) :
    (∑ i ∈ J, t.a i*f i)^2 ≤ t.q J * ∑ i ∈ J, t.a i*f i*f i := by
  unfold q
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun i _ => h.weights i
  · intro i _
    rw [mul_assoc]
    exact mul_nonneg (h.weights i) (mul_self_nonneg _)
  intro i _
  exact le_of_eq (by ring)

def lost (J : Finset I) (i : I) :=
  ∑ v ∈ univ \ t.common J, t.r v * (if v ∉ t.A i then t.occ J v else 0)

theorem lost_nn (h : t.Bounds) (J : Finset I) (i : I) : 0 ≤ t.lost J i :=
  sum_nonneg fun v _ => mul_nonneg (h.speed v)
    (by split <;> [exact t.occ_nn h _ _;exact le_rfl])

theorem lost_le (h : t.Bounds) (J : Finset I) (i : I) :
    t.lost J i ≤ t.rare J := by
  refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (h.speed v)
  split
  · exact le_rfl
  exact t.occ_nn h _ _

theorem lost_average (h : t.Bounds) (J : Finset I) :
    t.q J * t.rare J ≤ 2 * ∑ i ∈ J, t.a i*t.lost J i := by
  unfold rare lost
  simp only [mul_sum]
  rw [sum_comm (s:=J)]
  refine sum_le_sum fun v hv => ?_
  have he : t.q J ≤ 2*t.miss J v := by
    have hn := (mem_sdiff.mp hv).2
    exact le_of_not_ge fun hno => hn (mem_filter.mpr ⟨mem_univ _,hno⟩)
  refine (mul_le_mul_of_nonneg_right he (mul_nonneg (h.speed v) (t.occ_nn h J v))).trans_eq ?_
  rw [miss,mul_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : v ∈ t.A i <;> simp [hi] <;> ring

def slope (i j : I) := t.a j*Plant.dist t.A t.r (t.A i) j

theorem slope_nn (h : t.Bounds) (i j : I) : 0 ≤ t.slope i j :=
  mul_nonneg (h.weights j) (dnn t.A t.r h.speed (t.A i) j)

theorem price_one (h : t.Bounds) (T : Finset I) (S : Finset V) (i : I)
    (hi : i ∈ ready T t.A S) :
    t.n^2 * (t.lost (ready T t.A S) i)^2 ≤
      (t.n^2+t.rare (ready T t.A S))^2 *
        (t.q (ready T t.A S) * loss t.r (pin (t.A i) (curve T t.A (t.slope i) (t.n^2))) S) := by
  let J := ready T t.A S
  let u := load T t.A (t.slope i) S
  let b := t.n^2
  let f := Plant.dist t.A t.r (t.A i)
  have hn := h.base
  have hb : 0 < b := by unfold b;positivity
  have hl := t.lost_nn h J i
  have hr := t.rare_nn h J
  have hu : t.lost J i ≤ u := by
    unfold u load slope
    rw [t.off_plant]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ =>
      mul_nonneg (h.speed v) (by split <;> [exact t.occ_nn h _ _;exact le_rfl]))
  have hu' := hl.trans hu
  have hm : t.lost J i / (b+t.rare J) ≤ u/(b+u) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hu hb.le,
      mul_le_mul_of_nonneg_right (t.lost_le h J i) hu']
  rw [mul_comm ((t.n^2+_)^2)]
  apply (div_le_iff₀ (show 0 < (b+t.rare J)^2 by positivity)).mp
  rw [mul_div_assoc,← div_pow]
  have hw := drop T t.A t.r (t.A i) h.speed (t.slope_nn h i) hb (mem_filter.mp hi).2
  have hq : 0 ≤ t.q J := sum_nonneg fun _ _ => h.weights _
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 2) hb.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw hq)
  change b * (u / (b+u))^2 ≤ t.q J * (b / (b+u)^2 * ∑ j ∈ J, t.a j*f j*f j)
  have hc : u^2 ≤ _ := t.weighted_cs h J f
  rw [div_pow]
  convert mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ b/(b+u)^2) using 1 <;> ring

end Trial
end Barrier.Triples
