module
public import Asymptotic.LabelAverage
public import Asymptotic.GapSum

@[expose] public section
noncomputable section
namespace ErdosAsymptotic
open Finset Distance Prefix Grid

variable {α ι : Type*}

theorem avg_add (p : ℝ) (V : Finset α) (f g : Finset α → ℝ) :
    avg p V (fun S => f S + g S) = avg p V f + avg p V g := by
  unfold avg
  simp only [mul_add,sum_add_distrib]

variable [DecidableEq α]

/-- Combined ordinary bound on a one-tick grid. The outside size enters
only the resolution condition. All three coefficients pay one plant
probability before using the uniform envelope M. -/
theorem charge_sum_grid (V : Finset α) (I : Finset ι) (U : ι → Finset α)
    (hU : ∀ i ∈ I, U i ⊆ V) {e : ℕ} (hw : ∀ i ∈ I, (U i).card = e)
    {k j H D B M : ℝ} (hk : 0 < k) (hj : 0 ≤ j) (hh : 0 < H) (hd : 0 ≤ D)
    (hb : 0 ≤ B) (hm : 0 ≤ M)
    {N b : ℝ} (n shift : ℕ) (hs : (shift:ℝ) ≤ b) (hv : 2*(V.card:ℝ) ≤ b)
    (hn : b+n ≤ N) (hn' : 0 < N) (g : ℕ → ℝ) (hg : ∀ i < n, 0 ≤ g i)
    (cap : ∀ i < n, g i * ((b+i+1)/N)^e ≤ M) :
    (∑ i ∈ range n, g i * avg ((b+i+1)/N) V
      (charge I U k j H D B ((b+i+1-shift)/(b+i+1)))) ≤
    (I.card:ℝ) * M * B / k^2 *
      (8*k*shift*(Real.log (k+H) - Real.log k) +
        16*(j+4*D)*N + 96*(1+2*D^2)*N) := by
  have h0 : 0 ≤ b := (Nat.cast_nonneg shift).trans hs
  let p (i : ℕ) := (b+i+1-shift)/N
  let r (i : ℕ) := (b+i+1-shift)/(b+i+1)
  have hp (i : ℕ) (hi : i < n+shift) : 0 ≤ p i ∧ p i ≤ 1 := by
    have hi' : (i:ℝ)+1 ≤ n+(shift:ℝ) := by exact_mod_cast hi
    have := Nat.cast_nonneg (α := ℝ) i
    exact ⟨div_nonneg (by linarith) hn'.le,(div_le_one hn').mpr (by linarith)⟩
  have hr (i : ℕ) (_ : i < n) : 0 ≤ r i ∧ r i ≤ 1 := by
    have := Nat.cast_nonneg (α := ℝ) i
    exact ⟨div_nonneg (by linarith) (by positivity),
      (div_le_one (by positivity)).mpr (sub_le_self _ (by positivity))⟩
  have he (i : ℕ) : p (shift+i) = (b+i+1)/N := by unfold p; push_cast; ring
  have he' (i : ℕ) (_ : i < n) : p (shift+i) * r i = p i := by
    rw [he]
    unfold p r
    have hh' : 0 < b+i+1 := by positivity
    field_simp
  have a := gap_sum I U V hU hk hh.le hm p r g n shift hp hr he' (by
    intro i hi a ha
    rw [he,hw a ha]
    exact cap i hi)
  simp_rw [he] at a
  have o := integrated_omission I U V hU hh h0 hv n hn hn' g hg (fun _ => M)
    (fun _ _ => hm) (fun i hi x hx => by rw [hw x hx]; exact cap i hi)
  rw [sum_const,nsmul_eq_mul] at o
  have d := integrated_dense V I U hU hw (s := k^2) (by positivity) h0 hv n hn hn' g hg hm cap
  have d' := (le_div_iff₀' (by positivity : 0 < k^2)).mpr d
  let W (i : ℕ) (F : Finset α → ℝ) := g i * avg ((b+i+1)/N) V F
  have split (i : ℕ) :
      W i (charge I U k j H D B (r i)) =
      (8*B/k) * W i (gap I U k H (r i)) +
      ((j+4*D)*B/k^2) * W i (omission I U H) +
      (3*(1+2*D^2)*B) * W i (penalty I U (k^2)) := by
    unfold W charge
    rw [avg_add,avg_add,avg_scale,avg_scale,avg_scale]
    ring
  change (∑ i ∈ range n, W i (charge I U k j H D B (r i))) ≤ _
  simp_rw [split]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  refine (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 8*B/k))
    (mul_le_mul_of_nonneg_left o (by positivity : 0 ≤ (j+4*D)*B/k^2)))
    (mul_le_mul_of_nonneg_left d' (by positivity : 0 ≤ 3*(1+2*D^2)*B))).trans_eq ?_
  field_simp
  ring

end ErdosAsymptotic
