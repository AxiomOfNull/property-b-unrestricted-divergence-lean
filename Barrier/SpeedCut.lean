import Barrier.MasterCount

noncomputable section
namespace Barrier.Triples
open Finset ErdosAsymptotic.Grid Plant
open scoped Classical
variable {V I Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]
namespace Trial
variable (t : Trial V I Ω) {J : Finset I}

theorem common_sub (T : Finset I) (S : Finset V) (hp : 0 < t.q (ready T t.A S)) :
    t.common (ready T t.A S) ⊆ S := by
  intro v hv
  by_contra h
  have he : t.miss (ready T t.A S) v = t.q (ready T t.A S) :=
    sum_congr rfl fun i hi => if_pos fun hm => h ((mem_filter.mp hi).2 hm)
  have hl := (mem_filter.mp hv).2
  rw [he] at hl; linarith

theorem rare_rows :
    t.rare J = ∑ i ∈ J, t.a i * ∑ v ∈ t.A i \ t.common J, t.r v := by
  unfold rare occ
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have he : t.A i \ t.common J = (univ \ t.common J).filter fun v => v ∈ t.A i := by
    ext v;simp [and_comm]
  rw [he,sum_filter]
  exact sum_congr rfl fun v _ => by by_cases hv : v ∈ t.A i <;> simp [hv,mul_comm]

theorem short_common (h : t.Bounds) {m : ℝ}
    (ha : ∀ i ∈ J, m + t.n/t.D ≤ ∑ v ∈ t.A i, t.r v)
    (hc : ∑ v ∈ t.common J, t.r v ≤ m) :
    t.n*t.q J ≤ t.D*t.rare J := by
  have hd := zero_lt_one.trans_le h.loss
  rw [rare_rows,q,mul_sum,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have h₁ := sum_le_sum_of_subset_of_nonneg
    (inter_subset_right (s₁:=t.A i) (s₂:=t.common J)) (fun v _ _ => h.speed v)
  have h₂ : t.n / t.D ≤ ∑ v ∈ t.A i \ t.common J, t.r v := by
    have he := sum_sdiff (f:=t.r) (inter_subset_left (s₁:=t.A i) (s₂:=t.common J))
    rw [show t.A i \ (t.A i ∩ t.common J) = t.A i \ t.common J by ext; simp] at he
    linarith only [h₁,ha i hi,hc,he]
  exact (mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp h₂)
    (h.weights i)).trans_eq (by ring)

end Trial
end Barrier.Triples
