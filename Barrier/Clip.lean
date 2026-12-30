import Barrier.FullScreen
import Barrier.ContactIntegral
noncomputable section
namespace Barrier.Sign
open Finset ErdosAsymptotic.Grid Real
open scoped Classical
variable {V I X : Type} [Fintype V] [DecidableEq V] [Fintype X]

variable {U : Type} [Fintype U] [Nonempty U]
def stop (L t : ℕ) : Fin (L+2) := ⟨min t (L+1),by omega⟩
def readout (L : ℕ) (τ : V → U → ℕ) (x : V → U) (v : V) := stop L (τ v (x v))

theorem diff_cdf (f : U → ℕ) (k : ℕ) :
    pr (fun x => f x = k+1) = pr (fun x => f x ≤ k+1) - pr (fun x => f x ≤ k) := by
  have h := pr_split (fun x => f x ≤ k+1) (fun x => f x ≤ k)
  rw [show (fun x => f x ≤ k+1 ∧ f x ≤ k) = (fun x => f x ≤ k) by ext;omega,
    show (fun x => f x ≤ k+1 ∧ ¬ f x ≤ k) = (fun x => f x = k+1) by ext;omega] at h
  linarith

theorem stop_prob (L : ℕ) (f : U → ℕ) (t : Fin (L+2)) :
    pr (fun x => stop L (f x) = t) =
      if t.val = L+1 then 1-pr (fun x => f x ≤ L)
      else if t.val = 0 then pr (fun x => f x ≤ 0)
      else pr (fun x => f x ≤ t.val) - pr (fun x => f x ≤ t.val-1) := by
  by_cases he : t.val = L+1
  · rw [if_pos he,show (fun x => stop L (f x) = t) = (fun x => ¬ f x ≤ L) by
      ext;simp only [Fin.ext_iff,stop];omega]
    have h := pr_split (fun _ : U => True) (fun x => f x ≤ L)
    simp only [true_and,show pr (fun _ : U => True) = 1 by simp [pr,bit]] at h
    linarith
  rw [if_neg he]
  by_cases hz : t.val = 0
  · rw [if_pos hz]
    exact pr_congr fun x => by simp only [Fin.ext_iff,stop];omega
  rw [if_neg hz,← show t.val-1+1 = t.val by omega]
  simp only [Nat.add_sub_cancel]
  rw [← diff_cdf]
  exact pr_congr fun x => by simp only [Fin.ext_iff,stop];omega

theorem avg_clip {L : ℕ} (f : U → ℕ) (g : Bool → U → ℕ)
    (hc : ∀ k ≤ L, E (fun a => pr (fun x => g a x ≤ k)) = pr (fun x => f x ≤ k))
    (t : Fin (L+2)) :
    E (fun a => pr (fun x => stop L (g a x) = t)) = pr (fun x => stop L (f x) = t) := by
  simp_rw [stop_prob]
  by_cases he : t.val = L+1
  · simp only [he,ite_true,E_sub,E_const,hc L le_rfl]
  have hl : t.val ≤ L := by omega
  by_cases hz : t.val = 0
  · simp only [if_neg he,if_pos hz,hc _ (Nat.zero_le L)]
  simp only [if_neg he,if_neg hz,E_sub,hc _ hl,hc _ (Nat.sub_le _ _ |>.trans hl)]

end Barrier.Sign
