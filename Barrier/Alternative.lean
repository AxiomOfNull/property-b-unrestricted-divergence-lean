import Barrier.TerminalLevel

noncomputable section
namespace Barrier.Arena
open Finset ErdosAsymptotic.Exchange ErdosAsymptotic.Colour
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

open scoped Classical
variable {A : Arena V I} {c : Bool} {f : A.Assignment c} {b : I}

theorem Failed.minimum (h : Failed A c f b) :
    ∃ x ∈ A.edge b, A.startAt c (A.time c x) b ∧ A.time c x ≤ A.cut c := by
  obtain ⟨v,hv⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) h.two)
  obtain ⟨hv',he⟩ := mem_filter.mp hv
  obtain ⟨x,hx,hh⟩ := exists_min_image (A.edge b) (A.time c) ⟨v,hv'⟩
  exact ⟨x,hx,⟨hh,x,hx,rfl⟩,(hh v hv').trans ((A.exactCut c _).mpr he)⟩

variable (S : Restrict.Board V I) (A : Arena V I) (a : Bool → ℕ) (m j₀ : ℕ)
def residualError (c : Bool) :=
  A.Obstacle c ∨ A.early c (a c) ∨ A.Jam c (A.cut c - m*A.step) ∨
  Collision (A.time c) 0 (A.cut c) ∨
  ∃ b ∈ A.rows (!c), ∃ s, a c < s ∧ s ≤ A.cut c ∧ A.startAt c s b ∧
    (A.issue c s m b ∨ ∃ j, j₀ < j ∧ j ≤ A.J ∧ A.Prescribed c b s j)

def exceptional :=
  escaped S A a ∨ ∃ c, A.residualError a m j₀ c

theorem alternative (bad : S.bad) (he : A.edge = S.edge) (hc : ∀ c, a c ≤ A.cut c)
    (hm : 100 ≤ m) (hj : 4*m ≤ A.J) :
    exceptional S A a m j₀ ∨
    ∃ c, ∃ b ∈ A.rows (!c), ∃ s, a c < s ∧ s ≤ A.cut c ∧ A.startAt c s b ∧
      ∃ j, 100 ≤ j ∧ j ≤ j₀ ∧ A.Wins c b s j := by
  by_cases hx : exceptional S A a m j₀
  · exact Or.inl hx
  right
  have hh (c) : ¬ A.residualError a m j₀ c := fun hc => hx (Or.inr ⟨c,hc⟩)
  obtain ⟨c,f,b,h,hb⟩ := failed_of_board S A a bad he hc
    (fun c ho => hh c (Or.inl ho)) (fun c ht => hh c (Or.inr (Or.inl ht)))
    (fun hi => hx (Or.inl hi))
  have hz := hh c
  unfold residualError at hz
  simp only [not_or] at hz
  obtain ⟨x,hx,hs,hu⟩ := h.minimum
  have hn := hz.2.2.2.2
  have hno : ¬ (A.issue c (A.time c x) m b ∨
      ∃ j, j₀ < j ∧ j ≤ A.J ∧ A.Prescribed c b (A.time c x) j) :=
    fun hf => hn ⟨b,h.member,_,hb x hx,hu,hs,hf⟩
  obtain ⟨j,h₁,h₂,hw⟩ :=
    (h.decide_level hs hm hj hz.2.2.1 hz.2.2.2.1).resolve_left (fun hi => hno (Or.inl hi))
  exact ⟨c,b,h.member,_,hb x hx,hu,hs,j,h₁,le_of_not_gt
    (fun he => hno (Or.inr ⟨j,he,h₂,hw.1⟩)),hw⟩

end Barrier.Arena
