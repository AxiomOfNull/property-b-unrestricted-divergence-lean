import Barrier.Arena

noncomputable section
namespace Barrier.Arena
open Finset ErdosAsymptotic.Exchange ErdosAsymptotic.Colour
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

open Restrict
variable {A : Arena V I} {c : Bool} (i : A.Job c) (f : A.Assignment c)
def topTwo (x : V) :=
  ∃ y ∈ A.edge i.val, A.time c y = A.last c i ∧
      ∀ z ∈ A.edge i.val, z ≠ y → A.time c z ≤ A.time c x

/-- These are tests on the ranks before optimization. -/
def Obstacle (A : Arena V I) (c : Bool) :=
  ∃ i : A.Job c, ∀ x ∈ A.edge i.val, topTwo i x →
    A.blocked c x ∨ A.time c x + 2*A.J*A.step < A.last c i

theorem ready (h : ¬ A.Obstacle c) : A.Ready c := by
  intro r
  by_contra hn
  refine h ⟨r,fun x hx h₂ => ?_⟩
  by_cases hb : A.blocked c x
  · exact Or.inl hb
  exact Or.inr (lt_of_not_ge fun h' => hn ⟨x,hx,hb,h',h₂⟩)

def early (A : Arena V I) (c : Bool) (a : ℕ) :=
  ∃ i : A.Job c, ∀ x ∈ A.edge i.val, A.time c x ≤ a + 2*A.J*A.step

theorem selected {a : ℕ} (h : ¬ A.early c a) {x : V} (hx : 0 < f.cost x) :
    a < A.time c x := by
  obtain ⟨i,rfl⟩ := used_has_row f.opt x hx
  by_contra! hn
  exact h ⟨i,fun v hv => (below i hv).trans
    (((f.opt.valid i).2.2.1).trans (Nat.add_le_add_right hn _))⟩

variable (s : Board V I) (A : Arena V I) (a : Bool → ℕ)

def escaped :=
  ∃ b i, s.live b i ∧ i ∉ A.rows b ∧
    ∀ x ∈ s.edge i, a (!b) < A.time (!b) x

theorem failed_of_board (bad : s.bad) (he : A.edge = s.edge)
    (hc : ∀ c, a c ≤ A.cut c)
    (ho : ∀ c, ¬ A.Obstacle c) (ht : ∀ c, ¬ A.early c (a c))
    (hi : ¬ escaped s A a) :
    ∃ c, ∃ f : A.Assignment c, ∃ b, Failed A c f b ∧
      ∀ v ∈ A.edge b, a c < A.time c v := by
  classical
  let F := fun c => Classical.choice (optimize A c (ready (ho c)))
  obtain ⟨b,i,hl,hf⟩ := bad (flip F)
  have h (v : V) (hv : v ∈ s.edge i) : a (!b) < A.time (!b) v := by
    by_cases hv' : A.start v = !b
    · have h' := hf v hv
      unfold flip at h'
      rw [hv'] at h'
      apply selected (F (!b)) (ht (!b))
      by_contra hn
      rw [ite_eq_right hn] at h'
      cases b <;> contradiction
    exact (hc _).trans_lt (lt_of_not_ge fun hh => hv' ((A.exactCut _ _).mp hh))
  have hm : i ∈ A.rows b := Classical.byContradiction fun hh => hi ⟨b,i,hl,hh,h⟩
  refine ⟨!b,F (!b),i,failure F i ?_ ?_,?_⟩
  · simpa using hm
  · simpa [he] using hf
  simpa [he] using h

end Barrier.Arena
