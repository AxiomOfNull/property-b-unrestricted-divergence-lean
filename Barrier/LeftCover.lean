import Barrier.Erratic

noncomputable section
namespace Barrier.ShortCut
open Finset ErdosAsymptotic.Grid Real Plant
open scoped Classical
variable {V I C : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Rows Factory Restrict
variable (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R l : ℕ} [NeZero (size n k)] {a A η X B g : ℝ}



variable {s t : ℕ} {F : Finset V} {d : ℝ}




open Arena

def unresolved (G : Arena V I) (c : Bool) (m j : ℕ) :=
  G.Jam c (G.cut c - m*G.step) ∨
  ∃ i ∈ G.rows (!c), ∃ s, 0 < s ∧ s ≤ G.cut c ∧ G.startAt c s i ∧
    ((s+4*m*G.step ≤ G.cut c ∧ G.TerminalTest c i s (G.finalLevel c s)) ∨
      ∃ l, j < l ∧ l ≤ G.J ∧ G.Prescribed c i s l)

def leftOver (G : Arena V I) (m j : ℕ) := ∃ c, unresolved G c m j

def other (n k U Z R J : ℕ) (g : ℝ) (x : V → Fin (size n k)) :=
  let rows := usual S q n g
  let M := run n k U R S (rows c) (span k U Z) 0
  erratic S q c n k U Z R g x ∨
    (∃ i ∈ rows c, filled M (S.edge i) (2*J*(100*k)) x) ∨
    Collision (fun v => M.time v (x v)) 0 (span k U Z) ∨ broad S rows c n k U Z R x

variable (h : Fits n k U T R) (hi : Bool → ℕ)
    (sum : hi true + hi false = 2*cut k U) (m J j Z : ℕ)

theorem left_cover (hm : 4*m ≤ J) (hu : ∀ c, hi c+J*(100*k)+2*J*(100*k) ≤ span k U Z)
    (hz : ∀ c, ∀ i ∈ usual S q n g c, 1 < (S.edge i).card)
    (x : V → Fin (size n k))
    (hx : rest S (game S (usual S q n g) h hi sum J x) (speed S.fresh R)
      (fun _ => 0) m j d n) :
    leftOver (game S (usual S q n g) h hi sum J x) m j ∨
    ∃ c ∈ univ, other S q c n k U Z R J g (reflect c x) := by
  let G := game S (usual S q n g) h hi sum J x
  obtain ⟨he,hn⟩ := hx
  rcases he with ⟨b,i,hl,hb,hv⟩|⟨c,hc⟩
  · exact Or.inr ⟨!b,mem_univ _,Or.inl ⟨i,by rw [Bool.not_not];exact hl,
      by rw [Bool.not_not];exact hb,hv⟩⟩
  have h₁ := hu c
  rcases hc with ho|he|hj|ht|⟨i,hi',s,hs,hs',hstart,hissue⟩
  · rcases obstacle_split c G m (by change m ≤ 2*J;omega) (hz c) ho with hh|hh
    · exact Or.inl ⟨c,Or.inl hh⟩
    have ht : twins G (!(!c)) m := by rw [Bool.not_not];exact hh
    exact (hn (!c) (Or.inr ht)).elim
  · obtain ⟨i,hh⟩ := he
    exact Or.inr ⟨c,mem_univ _,Or.inr (Or.inl ⟨i.val,i.property.1,fun v hv => (hh v hv).trans (Nat.zero_add _).le⟩)⟩
  · exact Or.inl ⟨c,Or.inl hj⟩
  · obtain ⟨v,w,hv,hw,hne,heq⟩ := ht
    exact Or.inr ⟨c,mem_univ _,Or.inr (Or.inr (Or.inl
      ⟨v,w,hv,hw.trans (by change hi c ≤ _;omega),hne,heq⟩))⟩
  rcases hissue with (h₀|htest|hterm)|hpres
  · obtain ⟨e,he,hc,hv⟩ := h₀
    refine Or.inr ⟨c,mem_univ _,Or.inr (Or.inr (Or.inr
      ⟨i,hi',e,he,hc,fun v hv => lt_of_lt_of_le hs (hstart.1 v hv),?_⟩))⟩
    intro v hh
    change s ≤ hi c at hs'
    exact (hv v hh).trans (by change s+J*(100*k)+2*J*(100*k) ≤ _;omega)
  · exact (hn c (Or.inl (Or.inl ⟨i,hi',htest⟩))).elim
  · exact Or.inl ⟨c,Or.inr ⟨i,hi',s,hs,hs',hstart,Or.inl hterm⟩⟩
  exact Or.inl ⟨c,Or.inr ⟨i,hi',s,hs,hs',hstart,Or.inr hpres⟩⟩

end Barrier.ShortCut
