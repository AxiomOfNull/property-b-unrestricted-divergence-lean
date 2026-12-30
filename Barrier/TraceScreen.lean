import Barrier.TiltIntegral

noncomputable section
namespace Barrier.Rows
open Finset ErdosAsymptotic.Grid
open scoped Classical
variable {V R ι : Type} [Fintype V] [DecidableEq V] {D : ℕ} [NeZero D]
    (M : System V (Fin D) R) (F : Finset V)

open Triples Plant
variable {r b : V → ℕ} {n Q H e : ℝ} {L : ℕ} {hn : 0 < velocity r F}

open ErdosAsymptotic.Colour
variable {s t u j : ℕ}

variable {I X : Type} [Fintype X] {B : I → V → ℝ}
  {σ : Sign.Screen I X (Sign.kernel B univ)} {z : X → V → Bool}

def screenError (σ : Sign.Screen I X (Sign.kernel B univ)) (P : X → Prop)
    (δ : ℝ) (i : I) :=
  Real.sqrt ((2*Real.exp (400*δ^2*∑ v, (B i v)^2)) *
    (σ.p i).avg (fun x => bit (P x)))

theorem mean_screen (hs : Sign.Full B σ z) (P : X → Prop) (i : I)
    (E Fresh : Finset V) {c δ : ℝ} (hc : |c| ≤ 49/50) (hd : |δ| ≤ 1/200)
    (hb : B i = biasPair F E Fresh c) :
    σ.μ.avg (fun x => screenWeight F E Fresh c δ (z x)*bit (P x)) ≤
      screenError σ P δ i := by
  have hh (v) : |polarity F v| ≤ 1 := by unfold polarity;split <;> norm_num
  have ha (v) : |B i v| ≤ 49/50 := by rw [hb];exact bias_small _ _ _ hc v
  have he := hs.screened i (polarity F) hd hh ha P
  have h₁ (x) : σ.L i x = Sign.likelihood (biasPair F E Fresh c) (z x) := by
    rw [hs.density,hb];rfl
  have h₂ : ∀ x, Sign.factor (B i) (polarity F) δ (z x) =
      Sign.factor (biasPair F E Fresh c) (polarity F) δ (z x) := fun x => by rw [hb]
  simp_rw [h₁,h₂] at he
  exact Real.le_sqrt_of_sq_le he

def watched (L j g : ℕ) (T : Finset ℕ) (S : ℕ → ℕ) (y : V → Fin (L+2)) :=
  ∃ k ∈ T, detected M F L (S k) j g y

def trialPr (L : ℕ) (P : (V → Fin (L+2)) → Prop) :=
  pr (fun y => P (Sign.readout L M.time y))

def testPr (b r : V → ℕ) (m L : ℕ) (σ : Law X) (z : X → V → Bool)
    (P : X → Prop) (Q : (V → Fin (L+2)) → Prop) :=
  σ.avg fun a => trialPr (reseed M b r m (z a)) L Q * bit (P a)

theorem screened_union {m : ℕ} (ht : Interior M b r m L) (hs : Sign.Full B σ z)
    (P : X → Prop) {J : Type} (T : Finset J) (Q : J → (V → Fin (L+2)) → Prop)
    (U : (V → Fin (L+2)) → Prop) (hu : ∀ y, U y → ∃ i ∈ T, Q i y) :
    trialPr M L U ≤ σ.μ.avg (fun a => bit (¬ P a)) +
      ∑ i ∈ T, testPr M b r m L σ.μ z P (Q i) := by
  unfold trialPr
  rw [Interior.mix M ht U,← hs.uniform]
  unfold testPr
  rw [← Law.sum σ.μ T (fun a i => trialPr (reseed M b r m (z a)) L (Q i)*bit (P a)),← Law.add]
  refine σ.μ.mono fun a => ?_
  by_cases hp : P a
  · simp only [bit_neg (not_not.mpr hp),bit_pos hp,mul_one,zero_add]
    exact union_bound (I:=T) (Q:=fun i x => Q i (Sign.readout L (reseed M b r m (z a)).time x))
      (fun x => hu _)
  simp only [bit_pos hp,bit_neg hp,mul_zero,sum_const_zero,add_zero]
  exact (pr_mono (B:=fun _ => True) (fun _ _ => trivial)).trans_eq (by simp [pr,bit])

end Barrier.Rows
