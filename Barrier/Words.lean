import Barrier.Incidence

/-! Ordered tuples coded by successive products. The null word is a
singleton. Tuples containing a blank or a repeated vertex are excluded
only in the tested arrays. The moment bounds keep all repetitions. -/
noncomputable section
namespace Barrier
open Real ErdosAsymptotic.Grid

noncomputable def Tuple (V : Type) : ℕ → Type
  | 0 => Unit
  | k+1 => Tuple V k × V

@[instance_reducible] noncomputable def tupleFin (V : Type) [Fintype V] : (k : ℕ) → Fintype (Tuple V k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 => @instFintypeProd _ _ (tupleFin V k) _

attribute [instance] tupleFin

variable {V X : Type}
noncomputable def unpack : (k : ℕ) → Tuple V k → List V
  | 0, _ => []
  | k+1, (w,x) => x :: unpack k w

def valid (J : V → Prop) (k : ℕ) (t : Tuple V k) :=
  (unpack k t).Nodup ∧ ∀ v ∈ unpack k t, J v

theorem inherit_valid (J : V → Prop) (s : ℕ) (a : Tuple V s) (b c v : V)
    (h : valid J (s+3) (((a,b),c),v)) :
    valid J (s+2) ((a,b),c) ∧ valid J (s+2) ((a,c),v) ∧ valid J (s+2) ((a,v),b) := by
  simp only [valid,unpack,List.forall_mem_cons] at *
  simp only [List.nodup_cons,List.mem_cons,not_or] at *
  obtain ⟨⟨⟨hv₁,hv₂,hv₃⟩,⟨hc₁,hc₂⟩,hb,h₀⟩,jv,jc,jb,j⟩ := h
  exact ⟨⟨⟨⟨hc₁,hc₂⟩,hb,h₀⟩,jc,jb,j⟩,⟨⟨⟨hv₁,hv₃⟩,hc₂,h₀⟩,jv,jc,j⟩,
    ⟨⟨⟨Ne.symm hv₂,hb⟩,hv₃,h₀⟩,jb,jv,j⟩⟩

variable [Fintype V] (q : Channel X V)

noncomputable def channel : (k : ℕ) → Channel X (Tuple V k)
  | 0 => {base := ⟨fun _ => 1,fun _ => zero_le_one,by change (∑ _ : Unit, (1:ℝ)) = 1; simp⟩
          pos := fun _ => one_pos
          g := fun _ _ => 1
          nn := fun _ _ => zero_le_one
          norm := fun _ => Law.const _ _}
  | k+1 => (channel k).tensor q

theorem channel_energy (s : ℕ) (z : X × X) :
    (channel q s).energy z = q.energy z ^ s := by
  induction s with
  | zero => simp [Channel.energy,channel]
  | succ k ih =>
    exact ((channel q k).tensor_energy q z).trans (by rw [ih,pow_succ])

def test [Fintype X] (μ : Law X) (q : Channel X V) (J : V → Prop) (k : ℕ) (L : ℝ) :=
  tail μ (channel q k) (valid J k) L

open Barrier.Matrix
/-- Uniform normalized form of Lemma M. No limit is needed and only
the order-two squared tail on the retained alphabet enters here. -/
theorem all_orders (s : ℕ) {a K ε : ℝ} (ha : 0 < a) (hK : 0 < K) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L₂ : ℝ, ∃ L : ℝ, 0 < L ∧
      ∀ {X V : Type} [Fintype X] [Fintype V] (μ : Law X) (q : Channel X V) (J : V → Prop),
        (μ.pair μ).avg (fun z => exp (3*a*q.energy z)) ≤ K →
        test μ q J 2 L₂ ≤ δ → test μ q J (s+2) L ≤ ε := by
  induction s generalizing ε with
  | zero =>
    refine ⟨ε,he,fun L₂ => ⟨max 1 L₂,by positivity,?_⟩⟩
    intro X V _ _ μ q J _ h
    refine le_trans (Law.mono _ ?_) h
    intro w
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    by_cases hh : valid J 2 w ∧ max 1 L₂ < (channel q 2).density μ w
    · rw [bit_pos hh,bit_pos (And.intro hh.1 ((le_max_right _ _).trans_lt hh.2))]
    · rw [bit_neg hh]; exact bit_nn _
  | succ s ih =>
    obtain ⟨δ,hd,h⟩ := ih (positive_tolerance s ha hK he)
    refine ⟨δ,hd,fun L₂ => ?_⟩
    obtain ⟨l,_,hl⟩ := h L₂
    obtain ⟨L,hL,h⟩ := lift_tail s ha hK he l
    refine ⟨L,hL,?_⟩
    intro X V _ _ μ q J hm h₂
    exact h μ (channel q s) q (valid J (s+2)) (valid J (s+3))
      (channel_energy q s) hm (inherit_valid J s) (hl μ q J hm h₂)

end Barrier
