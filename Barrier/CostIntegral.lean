import Barrier.RarePrice

noncomputable section
namespace Barrier.Triples
open Finset ErdosAsymptotic.Grid Plant
open scoped Classical
variable {V I Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]
namespace Trial
variable (t : Trial V I Ω) {J : Finset I}

variable {U : Type} [Fintype U] [Nonempty U] {L : ℕ}
  {τ : V → U → ℕ} {D : ℝ} {q : ℕ → ℝ} {W : I → ℝ}

def average (τ : V → U → ℕ) (q : ℕ → ℝ) (L : ℕ) (f : Finset V → ℝ) :=
  ∑ k ∈ range L, q k * E (fun x => f (mask τ (k+1) x))

theorem cost_sum (T : Finset I) (f : I → Finset V → ℝ) (S : Finset V) :
    t.cost T S f = ∑ i ∈ T, t.a i * (bit (t.A i ⊆ S) * loss t.r (pin (t.A i) (f i)) S) := by
  rw [cost,ready,sum_filter]
  exact sum_congr rfl fun i _ => by by_cases hi : t.A i ⊆ S <;> simp [bit,hi]

theorem scaled_cost (T : Finset I) (f : I → Finset V → ℝ) (h : t.Bounds)
    (hD : 0 < D) (hm : Mesh τ (fun v => t.r v/D) L)
    (hw : ∀ i ∈ T, 0 ≤ W i)
    (hq : ∀ i ∈ T, ∀ k < L, q k * pr (fun y => t.A i ⊆ mask τ (k+1) y) * D ≤ W i)
    {C : ℝ} (hp : 0 < C) (hf : ∀ i, Monotone (f i))
    (hu : ∀ i S, 0 ≤ f i S ∧ f i S ≤ C) :
    average τ q L (fun S => t.cost T S f) ≤ 2*C*(∑ i ∈ T, t.a i*W i) := by
  let g i S := C⁻¹*f i S
  have hg (i) : Monotone (g i) :=
    fun _ _ he => mul_le_mul_of_nonneg_left (hf i he) (by positivity)
  have h₁ (i S) : 0 ≤ g i S ∧ g i S ≤ 1 := by
    unfold g;rw [inv_mul_eq_div,div_le_iff₀ hp,one_mul]
    exact ⟨div_nonneg (hu i S).1 hp.le,(hu i S).2⟩
  have h₂ (i : I) (S : Finset V) :
      t.a i * (bit (t.A i ⊆ S) * loss t.r (pin (t.A i) (f i)) S) =
      (C*t.a i) * (bit (t.A i ⊆ S) * loss t.r (pin (t.A i) (g i)) S) := by
    have he : loss t.r (pin (t.A i) (g i)) S = C⁻¹ * loss t.r (pin (t.A i) (f i)) S := by
      rw [loss,loss,mul_sum]
      exact sum_congr rfl fun v _ => by unfold pin g;ring
    rw [he];field_simp
  unfold average
  simp_rw [cost_sum,h₂,E_sum,Plant.factor (C*_)]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  have hb := Plant.budget hD h.speed hm (t.A i) q (hw i hi) (hq i hi) (g i) (hg i) (h₁ i)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hb (mul_nonneg hp.le (h.weights i))).trans_eq
    (by ring : C*t.a i * (2*W i) = 2*C*(t.a i*W i)))
  rw [mul_sum]
  exact sum_le_sum fun k _ => by rw [mul_left_comm]

def total (T : Finset I) (S : Finset V) := t.logs T S + t.caps T S + t.square T S

def price := Real.log (t.n+t.Q)-Real.log t.n+2

theorem total_cost (T : Finset I) (h : t.Bounds)
    (hD : 0 < D) (hm : Mesh τ (fun v => t.r v/D) L)
    (hw : ∀ i ∈ T, 0 ≤ W i)
    (hq : ∀ i ∈ T, ∀ k < L, q k * pr (fun y => t.A i ⊆ mask τ (k+1) y) * D ≤ W i) :
    average τ q L (t.total T) ≤ 2*t.price*(∑ i ∈ T, t.a i*W i) := by
  have hp := sub_pos.mpr (Real.log_lt_log h.base (lt_add_of_pos_right _ h.cap))
  have h₁ := t.scaled_cost T (fun _ => t.logCap T) h hD hm hw hq hp
    (fun _ => (t.log_good h T).1) (fun _ => (t.log_good h T).2)
  have h₂ := t.scaled_cost T (fun _ => curve T t.A t.a t.Q) h hD hm hw hq one_pos
    (fun _ => (curve_good T t.A h.weights h.cap).1) (fun _ => (curve_good T t.A h.weights h.cap).2)
  have h₃ := t.scaled_cost T (fun i => curve T t.A (t.slope i) (t.n^2)) h hD hm hw hq one_pos
    (fun i => (curve_good T t.A (t.slope_nn h i) (sq_pos_of_pos h.base)).1)
    (fun i => (curve_good T t.A (t.slope_nn h i) (sq_pos_of_pos h.base)).2)
  have he : average τ q L (t.total T) =
      average τ q L (t.logs T) + average τ q L (t.caps T) + average τ q L (t.square T) := by
    simp only [average,total,E,sum_add_distrib,add_div,mul_add]
  rw [he]
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by unfold price;ring)

end Trial
end Barrier.Triples
