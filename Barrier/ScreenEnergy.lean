import Barrier.Screen
noncomputable section
namespace Barrier.Sign.Screen
open Finset ErdosAsymptotic.Grid ContactEstimates
variable {I X : Type} [Fintype X] [Fintype I] {G : I → I → ℝ}
    (s : Screen I X G) (w : I → ℝ)

def potential (x : X) := ∑ i, w i * s.D i x
def mass (x : X) := ∑ i, w i * s.L i x
def score (G : I → I → ℝ) (w : I → ℝ) := ∑ i, w i * ∑ j, w j * G i j

theorem rep (i : I) : ((s.p i).marginal s.T).avg (s.potential w) = ∑ j, w j * G i j := by
  calc
    _ = s.μ.avg (fun x => s.D i x * s.potential w x) := by
      exact sum_congr rfl fun x _ => by rw [s.output,mul_assoc]
    _ = _ := by
      simp only [potential,mul_sum,mul_left_comm (s.D i _) (w _),Law.sum,Law.mul,s.gram]

theorem square : s.μ.avg (fun x => s.potential w x ^ 2) = score G w := by
  unfold score
  simp_rw [← s.rep w]
  have eq (x) : s.potential w x ^ 2 = ∑ i, w i * (s.D i x * s.potential w x) := by
    rw [sq]
    conv_lhs => lhs; unfold potential
    rw [sum_mul]; simp only [mul_assoc]
  simp_rw [eq,Law.sum,Law.mul]
  exact sum_congr rfl fun i _ => congrArg (w i * ·) (sum_congr rfl fun x _ =>
    by rw [s.output,mul_assoc])

theorem upper (A : X → Prop) {K : ℝ} (hK : 0 ≤ K) (hm : ∀ x, A x → s.mass w x ≤ K)
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ i, w i * (s.p i).avg (fun x => bit (A x)^2 * (s.T x).avg f) ≤ K*s.μ.avg f := by
  have he : (s.μ.marginal s.T).avg f = s.μ.avg f :=
    sum_congr rfl fun x _ => by rw [s.stationary]
  rw [← he,Law.marginal_avg]
  conv_rhs => rw [Law.avg,mul_sum]
  have eq₁ (i) : w i * (s.p i).avg (fun x => bit (A x)^2 * (s.T x).avg f) =
      ∑ x, w i * (s.μ.p x * s.L i x * (bit (A x)^2 * (s.T x).avg f)) := by
    rw [Law.avg,mul_sum]; simp only [s.density]
  simp_rw [eq₁]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  let Z := bit (A x)^2 * (∑ y, (s.T x).p y * f y)
  have eq : ∑ i, w i * (s.μ.p x * s.L i x * Z) = s.mass w x * (s.μ.p x * Z) := by
    rw [mass,sum_mul]; exact sum_congr rfl fun i _ => by ring
  have hn := s.μ.nn x
  have hh := (s.T x).nonneg hf
  change (∑ i, w i * (s.μ.p x * s.L i x * Z)) ≤ K*(s.μ.p x * (s.T x).avg f)
  rw [eq]
  change s.mass w x * (s.μ.p x * (bit (A x)^2*(s.T x).avg f)) ≤ _
  by_cases ha : A x
  · rw [bit_pos ha,one_pow,one_mul]
    exact mul_le_mul_of_nonneg_right (hm x ha) (mul_nonneg hn hh)
  rw [bit_neg ha,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,mul_zero]
  exact mul_nonneg hK (mul_nonneg hn hh)

end Barrier.Sign.Screen
