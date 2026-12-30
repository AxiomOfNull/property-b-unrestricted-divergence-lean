import Barrier.Risk

noncomputable section
namespace Barrier.ShortCut
open Finset ErdosAsymptotic.Grid Real Plant
open scoped Classical
variable {V I C : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Rows Factory Restrict
variable (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R l : ℕ} [NeZero (size n k)] {a A η X B g : ℝ}



variable {s t : ℕ} {F : Finset V} {d : ℝ}


open ErdosAsymptotic.Colour

def heavyBlock (G : Arena V I) (r : V → ℕ) (c : Bool) (d n : ℝ) :=
  ∃ i : G.Job c, d*n ≤ velocity r ((G.edge i.val).filter (G.blocked c))

def immediate (G : Arena V I) (r : V → ℕ) (c : Bool) (m : ℕ) (d n : ℝ) :=
  (∃ i ∈ G.rows (!c), G.shortTest c m i) ∨ heavyBlock G r (!c) d n

theorem blocks_tail (G : Arena V I) (i : G.Job (!c)) (v : V) (hv : v ∈ G.edge i.val)
    (hb : G.blocked (!c) v) : G.active c i.val v := by
  obtain ⟨j,hj,hv',hu⟩ := hb
  rw [Bool.not_not] at hj
  refine ⟨j,hj,?_,?_⟩
  · ext w
    constructor
    · intro hw
      obtain ⟨hh,h₁⟩ := mem_inter.mp hw
      exact mem_singleton.mpr (by_contra fun hn => hu w hh hn (i.property.2 w h₁))
    intro hw
    rw [mem_singleton.mp hw]
    exact mem_inter.mpr ⟨hv',hv⟩
  intro w hw
  obtain ⟨h₀,h₁⟩ := mem_erase.mp hw
  have hh := hu w h₁ h₀
  rw [G.exactCut]
  cases c <;> cases he : G.start w <;> simp_all

variable (h : Fits n k U T R) (hi : Bool → ℕ)
    (sum : hi true + hi false = 2*cut k U) (J m : ℕ)

theorem cover_rank (hpos : 4*m*(100*k) < hi c) (x : V → Fin (size n k))
    (he : immediate (game S rows h hi sum J x) (speed S.fresh R) c m d n) :
    risk S rows c n k U T R (4*m) (hi c-1) d (reflect c x) := by
  let G := game S rows h hi sum J x
  let N := run n k U R S (rows c) (span k U T) 0
  let y := reflect c x
  let u := hi c-1-4*m*(100*k)
  have hh (i v) (hv : v ∈ G.edge i) (hp : G.active c i v) : v ∈ tails N (S.edge i) (hi c) y := by
    obtain ⟨j,hj,hv',hu⟩ := hp
    exact mem_filter.mpr ⟨hv,j,hj,hv',fun w hw hn =>
      hu w (mem_erase.mpr ⟨fun eq => hn (eq.symm ▸ hv),hw⟩)⟩
  unfold risk
  rw [Nat.sub_add_cancel (by omega : 1 ≤ hi c)]
  rcases he with ⟨i,hi',hf,hg,hb⟩|⟨i,hb⟩
  · have ht : above N (S.edge i) u y := by
      intro v hv
      have hv' : hi c < G.time c v + 4*m*(100*k) := hf v hv
      change u < G.time c v
      unfold u;omega
    obtain ⟨v,hv,w,hw,hn⟩ := one_lt_card.mp hg
    exact ⟨i,hi',ht,Or.inr ⟨ht,v,hh i v (mem_filter.mp hv).1 (hb v hv),w,
      mem_erase.mpr ⟨hn.symm,hh i w (mem_filter.mp hw).1 (hb w hw)⟩,
      (mem_filter.mp hv).2,(mem_filter.mp hw).2⟩⟩
  refine ⟨i.val,i.property.1,?_,Or.inl (hb.trans (sum_le_sum_of_subset_of_nonneg ?_
    (fun _ _ _ => Nat.cast_nonneg _)))⟩
  · intro v hv
    have hu : hi c < G.time c v := lt_of_not_ge fun h₁ =>
      (Bool.not_eq_self c).mp ((i.property.2 v hv).symm.trans ((G.exactCut c v).mp h₁))
    change u < G.time c v
    unfold u;omega
  intro v hv
  obtain ⟨hv,hv'⟩ := mem_filter.mp hv
  exact hh i.val v hv (blocks_tail c G i v hv hv')

end Barrier.ShortCut
