import Barrier.UniformTail

noncomputable section
namespace Barrier.Array
open Finset ErdosAsymptotic.Grid Real Barrier.Matrix
variable {X V : Type} [Fintype V] [Fintype X] [DecidableEq V]
    (μ : Law X) (E : X → Finset V) (q : Channel X V) (P : V → ℕ)

def epsAxis (ε M : ℝ) (i : ℕ) := ε/32 / (4^i * (4*M^2))

theorem cell_comparison {n D δ ρ ε L : ℝ}
    (hn : 0 < n) (hD : 1 ≤ D) (hr : 0 < ρ) (he : 0 < ε) (hL : 0 < L)
    (hp : ∀ v ∈ high μ E n δ, q.base.p v = 1/(D*n^2))
    (hg : ∀ x, ∀ v ∈ high μ E n δ, q.g x v = D*n*member E v x)
    (hj : ∀ v u, P v = P u → v ∈ high μ E n δ → u ∈ high μ E n δ)
    (T : Finset V) (hT : ∀ v, v ∈ T ↔ q.retain P (fun w => w ∈ high μ E n δ) ρ v)
    (p : X → V → ℝ) (hs : ∀ x, Product.Safe (p x))
    (hq : ∀ x v, v ∈ T → (q.collapse P).g x v = (D*n)*p x v)
    (h₀ : ∀ x v, v ∉ T → p x v = 0)
    (i : ℕ)
    (hm : prob (μ.pair μ) (rare E T) * (μ.pair μ).avg
      (fun z => common E z ^ ((i+1)*2)) ≤ (ε/2)^2)
    (ht : tailSq μ E (fun _ => True) n (i+1) L ≤ ε/64 / D^(i+1))
    (hloss : q.smoothLoss P μ i (D^(i+1)*L) ≤ epsAxis ε (D^(i+1)*L) i)
    (hN : (1/ρ)^(i+1)*(((i+1:ℕ):ℝ)^2*(1/n)) ≤ ε/16) :
    error μ E (Product.mixture μ p hs) (i+1) ≤ ε := by
  have hd : 0 < D := by linarith
  let H := high μ E n δ
  let M := D^(i+1)*L
  have hM : 0 < M := by unfold M; positivity
  have hc (x v) (hv : v ∈ H) : (q.sample x).p v ≤ 1/n := by
    change q.base.p v * q.g x v ≤ _
    rw [hp _ hv,hg _ _ hv,← mul_assoc,show 1/(D*n^2)*(D*n) = 1/n by field_simp]
    exact mul_le_of_le_one_right (by positivity) (by unfold member bit; split <;> norm_num)
  have hb : test μ q (fun v => v ∈ H) (i+1) M ≤ ε/64 := by
    rw [test_eq μ E H q hn hd hp hg]
    exact (mul_le_mul_of_nonneg_left ((kept_small μ E _ _ _ _).trans ht)
      (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
  have hl : 4^i * (4*M^2 * q.smoothLoss P μ i M) ≤ ε/32 := by
    rw [← mul_assoc,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hloss
  have hu : q.deviation P μ (fun v => v ∈ T) (i+1) ≤ ε/2 := by
    rw [show (fun v => v ∈ T) = _ from funext (fun v => propext (hT v))]
    refine (q.project_error P μ (fun v => v ∈ H) hj hr hM (by positivity) hc i).trans ?_
    linarith only [hb,hl,hN]
  refine (all_error μ E p hs T (i+1) h₀ le_rfl (by positivity) hm).trans ?_
  have hsub (v) (hv : v ∈ T) := ((hT v).mp hv).1
  rw [retained_error μ E q P p hs T hn hd (fun v hv => hp _ (hsub v hv))
    (fun x v hv => hg x _ (hsub v hv)) hq] at hu
  have hhalf : ε/2 ≤ D^(i+1)*(ε/2) :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ hD)
  have hh := le_of_mul_le_mul_left (hu.trans hhalf) (by positivity : 0 < D^(i+1))
  exact (add_le_add hh le_rfl).trans_eq (by ring)

end Barrier.Array
