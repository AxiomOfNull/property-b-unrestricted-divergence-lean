import Barrier.PrescribedWindow

noncomputable section
namespace Barrier.Close
open Rows Factory Finset ErdosAsymptotic.Grid Real Restrict ShortCut Arena
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
    {S : Board V I} {q : Rates} {rows : Bool → Finset I} {c : Bool}
    {n k U T R t u w j s J l : ℕ} [NeZero (size n k)] {A η X B g : ℝ}

def saving (j : ℕ) := 100 * exp (10-(j:ℝ)/20)
def price (A : ℝ) (j : ℕ) := (wide j)^3 * 403 * overhead * (8*A^2) * saving j

theorem charge_pos (j : ℕ) (f : Bool) : 0 < charge j f := by
  unfold charge concession;positivity

theorem price_nonneg (A : ℝ) (j : ℕ) : 0 ≤ price A j := by
  have := overhead_pos
  unfold price wide saving;positivity

theorem reprice {a b p x d y z H : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hp : 0 ≤ p) (he : 0 < H)
    (h₁ : a * b ≤ 2*A^2*n*x * y)
    (h₂ : z*d ≤ (wide j)^3*(403*n)*overhead)
    (h₃ : H * (p*y) ≤ saving j) :
    p*(a*z)*b*d ≤ price A j * (n/2:ℝ)^2*x/H := by
  have ho := overhead_pos
  rw [le_div_iff₀ he]
  calc
    _ = (z*d)*((a*b)*(H*p)) := by ring
    _ ≤ ((wide j)^3*(403*n)*overhead)*((2*A^2*n*x*y)*(H*p)) :=
      mul_le_mul h₂ (mul_le_mul_of_nonneg_right h₁ (by positivity))
        (by positivity) (by unfold wide;positivity)
    _ = ((wide j)^3*403*overhead*(8*A^2)*(n/2:ℝ)^2*x)*(H*(p*y)) := by ring
    _ ≤ ((wide j)^3*403*overhead*(8*A^2)*(n/2:ℝ)^2*x)*saving j :=
      mul_le_mul_of_nonneg_left h₃ (by unfold wide;positivity)
    _ = _ := by unfold price;ring

variable (h : Control S q rows n k U T R A η X B g)
    {i e : I} {v : V} 
include h

theorem Control.growing_price {f : Bool} (hj : 100 < j) (hi : i ∈ rows (!c))
    (he : e ∈ rows c) (hc : S.edge e ∩ S.edge i = {v})
    (hw : s+1+j*(100*k)+100*k ≤ span k U T) :
    let M := sys S rows c n k U T R
    let z := prescribedFrame s j (100*k) f
    z.cost M (S.edge i) (speed S.fresh R) * exterior M z.w (S.edge e \ S.edge i) * size n k ≤
      price A j * (n/2:ℝ)^2 * weights S q c i e / charge j f := by
  intro M z
  let r := speed S.fresh R
  have hz : z.w ≤ span k U T := hw
  have ht : s ≤ z.t ∧ z.t ≤ span k U T ∧ z.j*(100*k) ≤ z.t-s := by
    have := Nat.mul_le_mul_right (100*k) (show j-1 ≤ j by omega)
    cases f <;> simp [z,prescribedFrame,ordinary] <;> omega
  have hu : z.w ≤ s+(j+2)*(100*k) := by
    change s+1+j*(100*k)+100*k ≤ _
    rw [Nat.add_mul];have := h.fit.fine;omega
  have hd := h.usual_size hi
  have ha := sharp M h.fit (window S (rows c) _ _ h.fit).band (profile S _ _ _ h.fit)
    ht.1 ht.2.1 hz hu ht.2.2 h.nn h.small (h.width _ _ hi) (h.width _ _ he)
    (by linarith only [hd.1,h.np]) (speed_le _ h.fit.nonzero v) hc
  rw [h.pair hi he hc] at ha
  have hb := (front_bound h.fit (by omega : 1 ≤ j) le_rfl hd.2 s).2
  have hp : 0 ≤ front (S.edge i) (size n k) r s z.u := by
    have := overhead_pos
    unfold front multiplier velocity boost Rows.width;positivity
  have heq : z.cost M (S.edge i) r =
      (4/3:ℝ)^z.j * ((∏ x ∈ S.edge i, density M s z.t x) *
        front (S.edge i) (size n k) r s z.u) := by
    simp only [z,Rows.Frame.cost,prescribedFrame,ordinary,insidePrice,front,Nat.cast_ofNat]
    ring
  rw [heq]
  exact reprice (prod_nonneg fun _ _ => density_nn _ _ _ _)
    (prod_nonneg fun _ _ => pr_nn _) (wnn S q _ _ _) (exp_pos _).le hp
    (by positivity) (charge_pos _ _) ha hb (combine_tail j f)

end Barrier.Close
