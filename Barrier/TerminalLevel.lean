import Barrier.Level

noncomputable section
namespace Barrier.Arena
open Finset ErdosAsymptotic.Exchange ErdosAsymptotic.Colour
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

open scoped Classical
variable (A : Arena V I) (c : Bool) (s m : ℕ)
def finalLevel := min A.J ((A.cut c-s)/(4*A.step))

def startAt (b : I) := (∀ v ∈ A.edge b, s ≤ A.time c v) ∧ ∃ v ∈ A.edge b, A.time c v = s

def active (b : I) (x : V) :=
  ∃ i ∈ A.rows c, A.edge i ∩ A.edge b = {x} ∧
    ∀ z ∈ (A.edge i).erase x, A.time c z ≤ A.cut c

def shortTest (b : I) :=
  (∀ v ∈ A.edge b, A.cut c < A.time c v + 4*m*A.step) ∧
  2 ≤ (group (A.edge b) (A.time c) (A.cut c)).card ∧
  ∀ v ∈ group (A.edge b) (A.time c) (A.cut c), A.active c b v

def issue (b : I) :=
  A.ManyShared c b s A.J ∨ A.shortTest c m b ∨
  (s+4*m*A.step ≤ A.cut c ∧ A.TerminalTest c b s (A.finalLevel c s))

theorem terminal_bounds (hm : 100 ≤ m) (hj : 4*m ≤ A.J)
    (hs : s+4*m*A.step ≤ A.cut c) :
    100 ≤ A.finalLevel c s ∧ A.finalLevel c s ≤ A.J ∧
    s+A.finalLevel c s*A.step ≤ A.cut c - m*A.step := by
  have hp : 0 < 4*A.step := Nat.mul_pos (by decide) A.step_pos
  have ha : m ≤ (A.cut c-s)/(4*A.step) := by
    rw [Nat.le_div_iff_mul_le hp,show m*(4*A.step) = 4*m*A.step by ring];omega
  have h₁ : m ≤ A.finalLevel c s := le_min (by omega) ha
  have h₂ : A.finalLevel c s ≤ (A.cut c-s)/(4*A.step) := min_le_right _ _
  rw [Nat.le_div_iff_mul_le hp,show A.finalLevel c s*(4*A.step) = 4*(A.finalLevel c s*A.step) by ring] at h₂
  have := Nat.mul_le_mul_right A.step h₁
  exact ⟨hm.trans h₁,min_le_left _ _,by omega⟩

variable {A c s m} {f : A.Assignment c} {b : I}
theorem short_of_near (h : Failed A c f b) (hs : A.startAt c s b)
    (hj : 4*m ≤ A.J) (hd : A.cut c < s+4*m*A.step)
    (hu : ¬ A.ManyShared c b s A.J) : A.shortTest c m b := by
  have he : group (A.edge b) (A.time c) (A.cut c) =
      (A.edge b).filter fun x => A.start x = c :=
    filter_congr fun v _ => A.exactCut c v
  refine ⟨fun v hv => hd.trans_le (Nat.add_le_add_right (hs.1 v hv) _),he.symm ▸ h.two,?_⟩
  intro v hv
  obtain ⟨hv',ht⟩ := mem_filter.mp hv
  obtain ⟨i,hi⟩ := used_has_row f.opt v (h.used v hv' ((A.exactCut c v).mp ht))
  have hg : f.dest i ∈ group (A.edge b) (A.time c) (s+A.J*A.step) := by
    rw [hi]
    exact mem_filter.mpr ⟨hv',ht.trans (hd.le.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _))⟩
  exact ⟨i.val,i.property.1,hi ▸ unique_contact f hu le_rfl i hg,
    fun z hz => (A.exactCut c z).mpr (i.property.2 _ (mem_erase.mp hz).2)⟩

theorem Failed.decide_level (h : Failed A c f b) (hs : A.startAt c s b)
    (hm : 100 ≤ m) (hj : 4*m ≤ A.J)
    (hjams : ¬ A.Jam c (A.cut c - m*A.step)) (hties : ¬ Collision (A.time c) 0 (A.cut c)) :
    A.issue c s m b ∨ ∃ j, 100 ≤ j ∧ j ≤ A.J ∧ A.Wins c b s j := by
  by_cases hu : A.ManyShared c b s A.J
  · exact Or.inl (Or.inl hu)
  by_cases hd : s+4*m*A.step ≤ A.cut c
  case neg => exact Or.inl (Or.inr (Or.inl (short_of_near h hs hj (lt_of_not_ge hd) hu)))
  obtain ⟨hk,hk',ht⟩ := terminal_bounds A c s m hm hj hd
  have hsub : ¬ A.ManyShared c b s (A.finalLevel c s) := by
    rintro ⟨i,hi,hc,he⟩
    exact hu ⟨i,hi,hc,fun v hv => (he v hv).trans
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk') _) _)⟩
  have hcol : ¬ Collision (A.time c) (s-A.finalLevel c s*A.step) (A.cut c) := by
    rintro ⟨x,y,hl,h₁,h₂,he⟩; exact hties ⟨x,y,Nat.zero_lt_of_lt hl,h₁,h₂,he⟩
  obtain ⟨x,hx,he⟩ := hs.2
  rcases win_or_terminal h hx he hk hk' (ht.trans (Nat.sub_le _ _)) ht hjams hcol hsub with hh|⟨j,h₁,h₂,hw⟩
  · exact Or.inl (Or.inr (Or.inr ⟨hd,hh⟩))
  exact Or.inr ⟨j,h₁,h₂.trans hk',hw⟩

end Barrier.Arena
