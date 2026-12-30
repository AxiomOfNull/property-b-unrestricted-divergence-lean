import Barrier.Invoice

noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Real Arena
variable {n k U T R : ℕ} [NeZero (size n k)] {F E : Finset V} {r : V → ℕ}
    {s j j₀ lo hi t : ℕ} {g : ℝ}



variable (S : Restrict.Board V I) (rows : Bool → Finset I) (c : Bool)
    (allow : I → I → Prop) {α : ℝ}

open Plant Series
variable {q : Restrict.Rates} {a K A m p : ℝ}

/-- With this choice of price the only error inequality required here
is a scalar sum over contacts and a single sign-screen complement. -/
theorem funded_of_total (h : RangeData S rows n k U T R j₀ hi g)
    (ha : 0 ≤ α) (lo : ℕ) (E F : Finset I)
    (live : ∀ i ∈ E, S.live c i) (opposite : ∀ i ∈ F, S.live (!c) i)
    (left : E ⊆ rows c) (right : F ⊆ rows (!c)) (hm : 0 < m) (hl : m ≤ part S q (!c) F)
    (he : Plant.Frame.Chosen.energy univ (prior S q c E (j₀+1) A) (projected S E) a ≤ K)
    (he' : SelfBound (law S q (!c) F (hm.trans_le hl)) (projected S F) a K)
    (covers : ∀ i ∈ rows (!c), ∀ e ∈ rows c, allow i e →
      ∀ v ∈ S.fresh, S.edge e ∩ S.edge i = {v} → e ∈ E ∧ i ∈ F)
    (total : ∀ {W : Type} [Fintype W]
      (σ : Sign.Screen (I × I) W (Sign.kernel (pairBias S) univ)) (z : W → V → Bool),
      Sign.Full (pairBias S) σ z → ∃ P, (invoice S rows c allow h ha lo σ P).total + p ≤ 1/4) :
    Funded S q rows n k U T R lo hi j₀ c A a K α p m g allow := by
  obtain ⟨W,inst,σ,z,hz⟩ := common_signs S
  obtain ⟨P,hp⟩ := total σ z hz
  refine ⟨E,F,I × I,W,inst,pairBias S,σ,z,P,invoice S rows c allow h ha lo σ P,
    hm.trans_le hl,live,opposite,fun i hi => h.width c i (left hi),
    fun i hi => h.width (!c) i (right hi),hl,he,he',hz,?_,hp⟩
  intro i hi v hv e he ha hc
  exact covers i.1 (mem_product.mp hi).1 e he ha v hv hc

end Barrier.Factory
