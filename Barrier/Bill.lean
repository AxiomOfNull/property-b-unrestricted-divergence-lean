import Barrier.Fee
noncomputable section
namespace Barrier.Plant
open Finset ErdosAsymptotic.Grid
variable {V U R Y : Type} [Fintype V] [DecidableEq V] [Fintype U] [Nonempty U]
    [Fintype Y] (T : Finset R) (A : R → Finset V) (r : V → ℝ)

def bill (b : ℝ) (S : Finset V) (i : R) :=
  price T A r b S i + price T A r 1 S i + countPrice T A r S i

theorem covers (hr : ∀ v, 0 ≤ r v) {b : ℝ} (hb : 0 < b) (S : Finset V) (i : R) :
    price T A r b S i ≤ bill T A r b S i ∧ price T A r 1 S i ≤ bill T A r b S i ∧
      countPrice T A r S i ≤ bill T A r b S i := by
  unfold bill
  have h₀ := pnn T A r hr hb S i
  have h₁ := pnn T A r hr one_pos S i
  have h₂ := cnn T A r hr S i
  constructor; · linarith
  constructor <;> linarith

theorem bill_nn (hr : ∀ v, 0 ≤ r v) {b : ℝ} (hb : 0 < b) (S : Finset V) (i : R) :
    0 ≤ bill T A r b S i :=
  (pnn T A r hr hb S i).trans (covers T A r hr hb S i).1

def Paid (s : Y → Finset V) (ρ : Y → ℝ) (w : R → ℝ) (n : ℝ) :=
  ∀ b : ℝ, 0 < b → ∀ i ∈ T, ∑ y, ρ y * (bit (A i ⊆ s y) * bill T A r b (s y) i) ≤ n^2*w i

def base (τ : V → U → ℕ) {L : ℕ} (y : Fin L × (V → U)) := mask τ (y.1.val+1) y.2
def density (q : ℕ → ℝ) {L : ℕ} (y : Fin L × (V → U)) := q y.1.val / Fintype.card (V → U)

theorem gridSum (τ : V → U → ℕ) (q : ℕ → ℝ) (L : ℕ) (g : Finset V → ℝ) :
    ∑ y : Fin L × (V → U), density q y * g (base τ y) =
    ∑ t ∈ range L, q t * E (fun x => g (mask τ (t+1) x)) := by
  rw [Fintype.sum_prod_type,← Fin.sum_univ_eq_sum_range (fun t => q t *
    E (fun x => g (mask τ (t+1) x)))]
  refine sum_congr rfl fun t _ => ?_
  rw [E,← mul_div_assoc,mul_sum]
  simp [density,base,div_eq_mul_inv,sum_mul,mul_right_comm]

theorem gridPaid {D n : ℝ} {L : ℕ} {τ : V → U → ℕ} {q : ℕ → ℝ} {w : R → ℝ}
    (hD : 0 < D) (hr : ∀ v, 0 ≤ r v) (hw : ∀ i ∈ T, 0 ≤ w i)
    (hm : Mesh τ (fun v => r v / D) L)
    (hq : ∀ i ∈ T, ∀ t < L, q t * pr (fun y => A i ⊆ mask τ (t+1) y) * D ≤ n^2*w i/6) :
    Paid T A r (base τ (L:=L)) (density q) w n := by
  intro b hb i hi
  rw [gridSum τ q L (fun S => bit (A i ⊆ S)*bill T A r b S i)]
  have hh {c : R → ℝ} {d : ℝ} (hc : ∀ j, 0 ≤ c j) (hd : 0 < d) :=
    budget hD hr hm (A i) q (show 0 ≤ n^2*w i/6 by have := hw i hi; positivity)
      (hq i hi) _ (curve_good T A hc hd).1 (curve_good T A hc hd).2
  have h₁ := hh (dnn A r hr (A i)) hb
  have h₂ := hh (dnn A r hr (A i)) one_pos
  have h₃ := hh (fun _ => zero_le_one) one_pos
  have add (f g : (V → U) → ℝ) : E (fun x => f x + g x) = E f + E g := by
    rw [E,E,E,sum_add_distrib,add_div]
  simp only [bill,price,countPrice,mul_add,add,sum_add_distrib]
  linarith only [h₁,h₂,h₃]

end Barrier.Plant
