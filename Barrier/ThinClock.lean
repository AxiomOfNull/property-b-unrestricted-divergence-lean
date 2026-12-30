import Barrier.TrialClock

noncomputable section
namespace Barrier.Triples
open Finset ErdosAsymptotic.Grid Plant
open scoped Classical
variable {V I Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]

variable {U : Type} [Fintype U] [Nonempty U]
namespace Plan
variable (p : Plan V I U) (d c w : ℕ) (S : Finset V)

theorem thin (h : p.Valid) (hu : p.highBound d w S) (Z : Finset V) (hz : p.cheap c w S Z) :
    (p.trial d c w S).thin Z := by
  let r := p.R w S
  let A := p.above d S
  let B := p.above c S
  let F := aloneLow B Z
  let f := fun v => p.D*p.r v/p.n
  let b := pr (box r)
  have hl (K : Finset V) (hk : K.card ≤ 2) :
      pr (fun x => box r x ∧ F x ∧ ∀ v ∈ K, A v (x v)) ≤ p.H*b*∏ v ∈ K, f v :=
    limited r A B K Z hz hk f hu
  have h₁ (v) : pr (fun x => box r x ∧ F x ∧ A v (x v)) ≤ p.H*b*f v := by
    simpa only [mem_singleton,forall_eq,prod_singleton] using hl {v} (by simp)
  have h₂ (v u) (hv : v ≠ u) :
      pr (fun x => box r x ∧ F x ∧ A v (x v) ∧ A u (x u)) ≤ p.H*b*f v*f u := by
    simpa [hv,mul_assoc] using hl {v,u} (by simp [hv])
  have hn (v) : 0 ≤ f v :=
    div_nonneg (mul_nonneg (zero_le_one.trans h.loss) (h.speed v)) h.base.le
  have hb := mul_nonneg h.small (pr_nn (box r))
  have ha (i) := (p.law.nn _).trans (h.draw i)
  have hlo (x : Draw V U) : (p.trial d c w S).low x Z = F x.1 := by
    unfold Trial.low F aloneLow
    congr 2
    ext v
    simp only [mem_filter];rfl
  simp only [Trial.thin,hlo]
  refine ⟨?_,?_,?_,?_,?_⟩
  · refine (mass_fst p.law r F).le.trans ?_
    change pr (fun x => box r x ∧ F x) ≤ p.H*b
    simpa using hl ∅ (by simp)
  · intro v
    exact (mass_fst p.law r (fun x => F x ∧ A v (x v))).le.trans (h₁ v)
  · intro v l i
    change wt (mass p.law r) (fun x => F x.1 ∧ A v (x.1 v) ∧ x.2 l = p.L i) ≤ _
    simp only [← and_assoc]
    exact (mass_one p.law r (fun x => F x ∧ A v (x v)) l (p.L i)).le.trans
      (mul_le_mul (h₁ v) (h.draw i) (p.law.nn _) (mul_nonneg hb (hn v)))
  · intro v l k i j hlk
    change wt (mass p.law r) (fun x => F x.1 ∧ A v (x.1 v) ∧ x.2 l = p.L i ∧ x.2 k = p.L j) ≤ _
    rw [show (fun x : Draw V U => F x.1 ∧ A v (x.1 v) ∧ x.2 l = p.L i ∧ x.2 k = p.L j) =
      (fun x => (F x.1 ∧ A v (x.1 v)) ∧ x.2 l = p.L i ∧ x.2 k = p.L j) by simp [and_assoc]]
    exact (mass_two p.law r (fun x => F x ∧ A v (x v)) hlk (p.L i) (p.L j)).le.trans
      (mul_le_mul (mul_le_mul (h₁ v) (h.draw i) (p.law.nn _) (mul_nonneg hb (hn v)))
        (h.draw j) (p.law.nn _) (mul_nonneg (mul_nonneg hb (hn v)) (ha i)))
  intro v u l k i j hv hlk
  change wt (mass p.law r) (fun x => F x.1 ∧ A v (x.1 v) ∧ A u (x.1 u) ∧
    x.2 l = p.L i ∧ x.2 k = p.L j) ≤ _
  rw [show (fun x : Draw V U => F x.1 ∧ A v (x.1 v) ∧ A u (x.1 u) ∧ x.2 l = p.L i ∧ x.2 k = p.L j) =
      (fun x => (F x.1 ∧ A v (x.1 v) ∧ A u (x.1 u)) ∧ x.2 l = p.L i ∧ x.2 k = p.L j) by simp [and_assoc]]
  have hp := mul_nonneg (mul_nonneg hb (hn v)) (hn u)
  exact (mass_two p.law r (fun x => F x ∧ A v (x v) ∧ A u (x u)) hlk (p.L i) (p.L j)).le.trans
    (mul_le_mul (mul_le_mul (h₂ v u hv) (h.draw i) (p.law.nn _) hp)
      (h.draw j) (p.law.nn _) (mul_nonneg hp (ha i)))

end Plan
end Barrier.Triples
