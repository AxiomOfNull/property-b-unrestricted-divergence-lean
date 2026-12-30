import Barrier.PairCharge

noncomputable section
namespace Barrier.Triples
open Finset ErdosAsymptotic.Grid Plant
open scoped Classical
variable {V I Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]
namespace Trial
variable (t : Trial V I Ω) {J : Finset I}

theorem occ_nn (h : t.Bounds) (J : Finset I) (v : V) : 0 ≤ t.occ J v :=
  sum_nonneg fun i _ => by split <;> [exact h.weights _;exact le_rfl]

theorem miss_nn (h : t.Bounds) (J : Finset I) (v : V) : 0 ≤ t.miss J v :=
  sum_nonneg fun i _ => by split <;> [exact h.weights _;exact le_rfl]

theorem miss_occ (J : Finset I) (v : V) : t.miss J v + t.occ J v = t.q J := by
  unfold miss occ q;rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by by_cases hv : v ∈ t.A i <;> simp [hv]

theorem rare_nn (h : t.Bounds) (J : Finset I) : 0 ≤ t.rare J :=
  sum_nonneg fun v _ => mul_nonneg (h.speed v) (t.occ_nn h J v)

def cost (T : Finset I) (S : Finset V) (f : I → Finset V → ℝ) :=
  ∑ i ∈ ready T t.A S, t.a i * loss t.r (pin (t.A i) (f i)) S

def logCap (T : Finset I) (S : Finset V) :=
  Real.log (t.n + min t.Q (load T t.A t.a S)) - Real.log t.n

def logs (T : Finset I) (S : Finset V) := t.cost T S (fun _ => t.logCap T)
def caps (T : Finset I) (S : Finset V) := t.cost T S (fun _ => curve T t.A t.a t.Q)
def square (T : Finset I) (S : Finset V) :=
  t.cost T S (fun i => curve T t.A (fun j => t.a j * Plant.dist t.A t.r (t.A i) j) (t.n^2))

theorem off_plant (J : Finset I) (i : I) :
    (∑ j ∈ J, t.a j * Plant.dist t.A t.r (t.A i) j) =
      ∑ v, t.r v * (if v ∉ t.A i then t.occ J v else 0) := by
  simp only [Plant.dist,mul_sum]
  have he (j : I) : t.A j \ t.A i = univ.filter (fun v => v ∈ t.A j ∧ v ∉ t.A i) := by
    ext v;simp
  simp_rw [he,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ t.A i
  · simp [hv]
  simp only [hv,not_false_eq_true,and_true,ite_true,occ,mul_sum]
  exact sum_congr rfl fun j _ => by by_cases hm : v ∈ t.A j <;> simp [hm,mul_comm]

theorem moment (J : Finset I) :
    t.bill J = 2 * ∑ v, t.r v * t.miss J v * t.occ J v := by
  let e i j := t.a i * (t.a j * Plant.dist t.A t.r (t.A i) j)
  have he (i j : I) : t.a i*t.a j*t.dist₂ i j = e i j + e j i := by
    unfold e dist₂;ring
  unfold bill
  simp_rw [he,sum_add_distrib]
  rw [sum_comm (f:=fun i j => e j i),← two_mul]
  congr 1
  unfold e
  simp_rw [← mul_sum,t.off_plant,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [miss,mul_sum,sum_mul]
  exact sum_congr rfl fun i _ => by by_cases hv : v ∈ t.A i <;> simp [hv];ring

theorem omission (T : Finset I) (S : Finset V) (f : Finset V → ℝ) :
    t.cost T S (fun _ => f) =
    ∑ v, t.r v * t.miss (ready T t.A S) v * (f S-f (S.erase v)) := by
  unfold cost loss
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [miss,mul_sum,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have ha := (mem_filter.mp hi).2
  simp only [pin,union_eq_left.mpr ha]
  by_cases hv : v ∈ t.A i
  · have he : S.erase v ∪ t.A i = S := by
      ext z
      by_cases hz : z = v
      · subst z;simp [hv,ha hv]
      simp only [mem_union,mem_erase,hz,ne_eq,not_false_eq_true,true_and]
      exact or_iff_left_of_imp (fun h => ha h)
    simp [hv,he]
  have he : S.erase v ∪ t.A i = S.erase v := union_eq_left.mpr
    (fun z hz => mem_erase.mpr ⟨fun h => hv (h ▸ hz),ha hz⟩)
  simp [hv,he]; ring

theorem deleted (T : Finset I) (S : Finset V) (v : V) :
    load T t.A t.a (S.erase v) = t.miss (ready T t.A S) v := by
  rw [load,miss,← sum_filter,ready,ready,filter_filter]
  congr 1
  ext i
  simp only [mem_filter]
  constructor
  · rintro ⟨hi,hh⟩
    exact ⟨hi,hh.trans (erase_subset _ _),fun hv => notMem_erase _ _ (hh hv)⟩
  rintro ⟨hi,hh,hn⟩
  exact ⟨hi,fun x hx => mem_erase.mpr ⟨fun h => hn (h ▸ hx),hh hx⟩⟩

end Trial
end Barrier.Triples
