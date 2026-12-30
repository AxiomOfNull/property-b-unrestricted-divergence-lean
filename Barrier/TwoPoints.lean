import Barrier.Sampled

noncomputable section
namespace Barrier.Array
open Finset ErdosAsymptotic.Grid Series
variable {X V : Type} [Fintype X] [Fintype V] [DecidableEq V] (μ : Law X) (F : X → Finset V)

theorem from_pairs {a K n A B : ℝ} (hn : 0 < n)
    (hs : ∀ x, ((F x).card:ℝ) ≤ n) (he : SelfBound μ F a K)
    (hv : ∀ v, prob μ (fun i => v ∈ F i) ≤ A/n)
    (hp : ∀ v w, v ≠ w → prob μ (fun i => v ∈ F i ∧ w ∈ F i) ≤ B/n^2) :
    Admissible μ F n a K A B := by
  refine ⟨hs,he,hv,?_⟩
  refine sum_eq_zero fun z _ => ?_
  obtain ⟨⟨t,v⟩,w⟩ := z
  have hh : ¬(valid (fun _ => True) 2 ((t,v),w) ∧
      B < n^2 * inclusion μ F 2 ((t,v),w)) := by
    rintro ⟨hh,h⟩
    have hne : w ≠ v := by simpa [unpack] using hh.1
    have heq : inclusion μ F 2 ((t,v),w) =
        prob μ (fun i => w ∈ F i ∧ v ∈ F i) := by
      exact congrArg μ.avg (funext fun i => by simp [occurs,unpack])
    rw [heq] at h
    exact h.not_ge ((le_div_iff₀' (by positivity : 0 < n^2)).mp (hp w v hne))
  rw [bit_neg hh,zero_mul]

end Barrier.Array
