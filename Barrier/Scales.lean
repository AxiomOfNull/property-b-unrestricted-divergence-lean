import Asymptotic.Targets
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

noncomputable section
namespace Barrier
open Real

/-- Exact parameter order of (15), (16), (18) and (19).
K,c,A,B,d and the cutoff ε must all be fixed before choosing η.
H is an upper envelope. The same ℓ works even for smaller bounded ratios h. -/
structure Scales (K c A B d ε η D P H : ℝ) (ℓ : ℕ) : Prop where
  positive : 0 < η
  small : η < min ε (1/4)
  point : D = (1 + log (1/η))^2
  big : 1 ≤ D
  pair : P = D^2 / η^2
  pair_large : D^2/η ≤ P
  rare : (exp (-d*D) + D/P)/η < ε
  envelope : H = K*(1+D)
  large : 1 ≤ H
  slots : ℓ = ⌈H^4⌉₊
  many : 0 < ℓ
  gap : ∀ h : ℝ, 0 < h → h ≤ H →
    A * ℓ * η + B / sqrt ((ℓ:ℝ)+1) + c/(2*H) < c/h

theorem polynomial_tail {t : ℝ} (ht : 1 ≤ t) :
    t^10 * exp (-t) ≤ 39916800 / t := by
  have ht' : 0 < t := by linarith
  have h := pow_div_factorial_le_exp t ht'.le 11
  norm_num [Nat.factorial] at h
  rw [exp_neg]
  have he := exp_pos t
  field_simp
  linarith only [h]

theorem cutoff_gap {t K c A B H : ℝ} {l : ℕ}
    (ht : 1 ≤ t) (hK : 1 ≤ K) (hc : 0 < c) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hH : H = K * (1+(1+t)^2)) (hl : l = ⌈H^4⌉₊)
    (htail : 2*A*(5*K)^5*39916800 + B < c/2*t) :
    ∀ h : ℝ, 0 < h → h ≤ H →
    A * l * exp (-t) + B / sqrt ((l:ℝ)+1) + c/(2*H) < c/h := by
  have ht' : 0 < t := by linarith
  have hK' : 0 < K := by linarith
  have h₁ : t ≤ H := by
    rw [hH]
    exact le_trans (by nlinarith : t ≤ 1+(1+t)^2) (le_mul_of_one_le_left (by positivity) hK)
  have h₀ : 1 ≤ H := ht.trans h₁
  have hp : 0 < H := ht'.trans_le h₁
  have h₂ : H ≤ 5*K*t^2 := by
    rw [hH,show 5*K*t^2 = K*(5*t^2) by ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hK'.le
  have hlo : H^4 ≤ (l:ℝ) := by rw [hl]; exact Nat.le_ceil _
  have hhi : (l:ℝ) ≤ 2*H^4 := by
    rw [hl]
    linarith only [one_le_pow₀ h₀ (n := 4),Nat.ceil_lt_add_one (by positivity : 0 ≤ H^4)]
  have hs : H^2 ≤ sqrt ((l:ℝ)+1) := by
    apply le_sqrt_of_sq_le
    rw [← pow_mul]
    norm_num
    linarith
  have e₁ : A*l*exp (-t)*H ≤ 2*A*(5*K)^5*39916800/t := by
    calc
      _ ≤ A*(2*H^4)*exp (-t)*H := by gcongr
      _ = 2*A*H^5*exp (-t) := by ring
      _ ≤ 2*A*(5*K*t^2)^5*exp (-t) := by gcongr
      _ = 2*A*(5*K)^5*(t^10*exp (-t)) := by ring
      _ ≤ 2*A*(5*K)^5*(39916800/t) :=
        mul_le_mul_of_nonneg_left (polynomial_tail ht) (by positivity)
      _ = _ := by ring
  have e₂ : B / sqrt ((l:ℝ)+1)*H ≤ B/t := by
    calc
      _ ≤ B / H^2 * H := by gcongr
      _ = B/H := by field_simp
      _ ≤ B/t := by gcongr
  intro h hh hle
  refine lt_of_lt_of_le ?_ (div_le_div_of_nonneg_left hc.le hh hle)
  rw [lt_div_iff₀ hp, add_mul,add_mul]
  have he : c/(2*H)*H = c/2 := by field_simp
  have hh' : (2*A*(5*K)^5*39916800 + B)/t < c/2 := (div_lt_iff₀ ht').mpr htail
  rw [add_div] at hh'
  linarith only [he,e₁,e₂,hh']

theorem choose_scales {K c A B d ε : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 < d) (he : 0 < ε) :
    ∃ η D P H : ℝ, ∃ ℓ : ℕ, Scales K c A B d ε η D P H ℓ := by
  let L := 2*A*(5*K)^5*39916800 + B
  obtain ⟨t,ht⟩ := exists_gt (max (max (4:ℝ) (2/ε)) (max (2/d) (L/(c/2))))
  simp only [max_lt_iff] at ht
  have ht' : 0 < t := by linarith [ht.1.1]
  have ht1 : 1 ≤ t := by linarith [ht.1.1]
  have ht2 : 2 < t*ε := (div_lt_iff₀ he).mp ht.1.2
  have ht3 : 2 < t*d := (div_lt_iff₀ hd).mp ht.2.1
  have ht4 : L < t*(c/2) := (div_lt_iff₀ (by positivity : 0 < c/2)).mp ht.2.2
  let η := exp (-t)
  let D := (1+t)^2
  let H := K*(1+D)
  have hη : 0 < η := exp_pos _
  have hηt : η*t ≤ 1 := by
    unfold η
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos t)]
    linarith [add_one_le_exp t]
  have hη4 : η < 1/4 := by nlinarith [ht.1.1]
  have hηe : 2*η < ε := by
    apply lt_of_mul_lt_mul_right _ ht'.le
    linarith only [ht2,hηt]
  have hD : 1 ≤ D := by unfold D; nlinarith
  have hD' : 0 < D := by linarith
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le hK (by linarith)
  refine ⟨η,D,D^2/η^2,H,⌈H^4⌉₊,hη,lt_min (by linarith) hη4,?_,hD,rfl,?_,?_,rfl,hH,
    rfl,Nat.ceil_pos.mpr (pow_pos (by linarith) _),
    cutoff_gap ht1 hK hc ha hb rfl rfl (by rw [mul_comm (c/2) t]; exact ht4)⟩
  · simp [D,η,exp_neg]
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  · have he₁ : exp (-d*D) ≤ η^2 := by
      rw [show η^2 = exp (-t+-t) by rw [exp_add]; exact sq η]
      apply exp_le_exp.mpr
      have hdt : t*t ≤ D := by unfold D; nlinarith
      nlinarith only [mul_le_mul_of_nonneg_left hdt hd.le,
        mul_le_mul_of_nonneg_left ht3.le ht'.le]
    have he₂ : D/(D^2/η^2) ≤ η^2 := by
      rw [show D/(D^2/η^2) = η^2/D by field_simp]
      exact div_le_self (by positivity) hD
    rw [div_lt_iff₀ hη]
    nlinarith only [he₁,he₂,mul_lt_mul_of_pos_right hηe hη]

end Barrier
