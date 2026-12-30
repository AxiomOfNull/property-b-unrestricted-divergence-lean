import Barrier.Prescribed
import Barrier.Qualify

noncomputable section
namespace Barrier.Arena
open Finset ErdosAsymptotic.Exchange ErdosAsymptotic.Colour
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

variable {A : Arena V I} {c : Bool} {f : A.Assignment c} {b : I} {s k : ℕ}

/-- No optimizer in the exceptional tests. -/
def ManyShared (A : Arena V I) (c : Bool) (b : I) (s k : ℕ) :=
  ∃ i ∈ A.rows c, 1 < (A.edge i ∩ A.edge b).card ∧
    ∀ v ∈ A.edge i, A.time c v ≤ s + k*A.step + 2*A.J*A.step

def TerminalTest (A : Arena V I) (c : Bool) (b : I) (s k : ℕ) :=
  ((group (A.edge b) (A.time c) (s+k*A.step)).card < k ∧
    ∃ x ∈ A.edge b, A.time c x = s ∧ ∃ i ∈ A.rows c,
      A.edge i ∩ A.edge b = {x} ∧ ∃ y ∈ A.edge i,
      A.time c y ≤ min (A.cut c) (s+2*A.J*A.step) ∧
      ∀ z ∈ A.edge i, z ≠ y → A.time c z ≤ s) ∨
  ∃ x ∈ group (A.edge b) (A.time c) (s+k*A.step), ∃ i ∈ A.rows c,
      A.edge i ∩ A.edge b = {x} ∧ ∀ z ∈ (A.edge i).erase x, A.time c z ≤ s-k*A.step

def Wins (A : Arena V I) (c : Bool) (b : I) (s j : ℕ) :=
  A.Prescribed c b s j ∧
  ∀ P : I → Prop, Bundle (A.Ticket c b s j P) 4 ∨ Bundle (A.Ticket c b s j (fun i => ¬ P i)) 3

theorem unique_contact (f : A.Assignment c) (hs : ¬ A.ManyShared c b s k)
    {j} (hj : j ≤ k) (i : A.Job c)
    (hi : f.dest i ∈ group (A.edge b) (A.time c) (s+j*A.step)) :
    A.edge i.val ∩ A.edge b = {f.dest i} := by
  have hm := (mem_filter.mp hi).1
  have ht := (mem_filter.mp hi).2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) s)
  have hc : (A.edge i.val ∩ A.edge b).card ≤ 1 := by
    apply le_of_not_gt
    intro hh
    exact hs ⟨i.val,i.property.1,hh,fun v hv =>
      (below i hv).trans (((f.opt.valid i).2.2.1).trans (Nat.add_le_add_right ht _))⟩
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr
    (mem_inter.mpr ⟨(f.opt.valid i).1,hm⟩)) (by simpa using hc)).symm

theorem win_or_terminal {T : ℕ} (h : Failed A c f b) {x : V} (hx : x ∈ A.edge b)
    (hx' : A.time c x = s) (hk : 100 ≤ k) (hk' : k ≤ A.J)
    (hc : s+k*A.step ≤ A.cut c) (ht : s+k*A.step ≤ T)
    (hjams : ¬ A.Jam c T) (hties : ¬ Collision (A.time c) (s-k*A.step) (A.cut c))
    (hs : ¬ A.ManyShared c b s k) :
    A.TerminalTest c b s k ∨ ∃ j, 100 ≤ j ∧ j ≤ k ∧ A.Wins c b s j := by
  classical
  obtain ⟨r,hr⟩ := used_has_row f.opt x (h.used x hx
    ((A.exactCut c x).mp (by omega)))
  have hm (j) : f.dest r ∈ group (A.edge b) (A.time c) (s+j*A.step) := by
    rw [hr];exact mem_filter.mpr ⟨hx,by omega⟩
  by_cases hg : Qualifies f b s k
  · right
    have he : ∃ j, 100 ≤ j ∧ Qualifies f b s j := ⟨k,hk,hg⟩
    let j := Nat.find he
    have hj : j ≤ k := Nat.find_min' he ⟨hk,hg⟩
    obtain ⟨hl,hq⟩ : 100 ≤ j ∧ Qualifies f b s j := Nat.find_spec he
    have hu := Nat.mul_le_mul_right A.step hj
    have he' : ¬ Collision (A.time c) (s-j*A.step) (A.cut c) := by
      rintro ⟨a,z,hz,hd,hne,hv⟩
      exact hties ⟨a,z,by omega,hd,hne,hv⟩
    obtain ⟨y,hy⟩ := contest h hl (hj.trans hk') (by omega) (by omega) hq hjams he'
      (unique_contact f hs hj)
    refine ⟨j,hl,hj,?_,hy.usable⟩
    by_cases low : j = 100 ∨ (group (A.edge b) (A.time c) (s+(j-1)*A.step)).card < j-1
    · exact hy.prescribe r (hm j) (Or.inl ⟨low,hr ▸ hx'⟩)
    push Not at low
    have hd : ¬ Qualifies f b s (j-1) :=
      fun hh => Nat.find_min he (m:=j-1) (show j-1 < j by omega) ⟨by omega,hh⟩
    unfold Qualifies at hd
    rw [and_iff_right low.2] at hd
    push Not at hd
    obtain ⟨i,hi,ht'⟩ := hd
    have hh : f.dest i ∈ group (A.edge b) (A.time c) (s+j*A.step) :=
      mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le j 1)) s)⟩
    exact hy.prescribe i hh (Or.inr (ht' _ (hy.tail i hh).2.1))
  left
  unfold Qualifies at hg
  by_cases hsmall : (group (A.edge b) (A.time c) (s+k*A.step)).card < k
  · obtain ⟨_,_,hcost,z,hz,he,hz'⟩ := f.opt.valid r
    have hcut := (A.exactCut c z).mpr (r.property.2 z hz)
    rw [hr,hx'] at hcost
    refine Or.inl ⟨hsmall,x,hx,hx',r.val,r.property.1,?_,z,hz,le_min hcut (he.trans_le hcost),?_⟩
    · rw [← hr];exact unique_contact f hs le_rfl r (hm k)
    simpa [hr,hx'] using hz'
  rw [and_iff_right (le_of_not_gt hsmall)] at hg
  push Not at hg
  obtain ⟨i,hi,ht'⟩ := hg
  exact Or.inr ⟨f.dest i,hi,i.val,i.property.1,unique_contact f hs le_rfl i hi,ht'⟩

end Barrier.Arena
