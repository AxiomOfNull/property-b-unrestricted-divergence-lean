import Barrier.ClockCount

noncomputable section
namespace Barrier.Triples
open Finset ErdosAsymptotic.Grid Plant
open scoped Classical
variable {V I Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]

variable {U : Type} [Fintype U] [Nonempty U]
namespace Plan
variable (p : Plan V I U) (d c w : ℕ) (S : Finset V)

def plays (T : Finset I) (x : V → U) (a : Fin 3 → V) :=
  let Y := mask p.time w x
  (p.trial d c w Y).win (ready T p.A Y) (x,a)

def score (T : Finset I) :=
  (p.law.iid (Fin 3)).avg fun a => pr (fun x => p.plays d c w T x a)

theorem partition (f : Finset V → (V → U) → ℝ) :
    ∑ Y, E (fun x => bit (box (p.R w Y) x) * f Y x) =
      E (fun x => f (mask p.time w x) x) := by
  rw [← E_sum univ (fun x Y => bit (box (p.R w Y) x) * f Y x)]
  congr 1
  funext x
  unfold R
  rw [sum_eq_single (mask p.time w x)]
  · rw [bit_pos ((cell_eq _ _ _ _).mpr rfl),one_mul]
  · intro Y _ hy
    rw [bit_neg (fun he => hy ((cell_eq _ _ _ _).mp he).symm),zero_mul]
  exact fun he => (he (mem_univ _)).elim

theorem partition_score (T : Finset I) :
    ∑ Y, wt (mass p.law (p.R w Y)) ((p.trial d c w Y).win (ready T p.A Y)) =
      p.score d c w T := by
  simp_rw [mass_wt]
  rw [partition p w (fun Y x => (p.law.iid (Fin 3)).avg
    (fun a => bit ((p.trial d c w Y).win (ready T p.A Y) (x,a))))]
  change E (fun x => (p.law.iid (Fin 3)).avg (fun a => bit (p.plays d c w T x a))) = _
  unfold score Law.avg pr E
  rw [sum_comm]
  simp only [← mul_sum,div_eq_mul_inv,sum_mul,mul_assoc]

theorem partition_bill (T : Finset I) :
    ∑ Y, pr (box (p.R w Y)) * p.bill T Y =
      E (fun x => p.bill T (mask p.time w x)) := by
  rw [← p.partition w (fun Y _ => p.bill T Y)]
  exact sum_congr rfl fun Y _ => by rw [pr,E,E,← sum_mul,div_mul_eq_mul_div]

theorem count_all (h : p.Valid) (ho : d ≤ c) (hu : ∀ Y, p.highBound d w Y)
    (T : Finset I) {m : ℝ} (hq : ∀ Y, p.qualified c w Y T m) :
    p.score d c w T*p.n^2 ≤
      144*p.H*p.D^2 * E (fun x => p.bill T (mask p.time w x)) := by
  rw [← partition_score,← partition_bill,sum_mul,mul_sum]
  exact sum_le_sum fun Y _ => (p.count d c w Y h ho (hu Y) T (hq Y)).trans_eq (by ring)

end Plan
end Barrier.Triples
