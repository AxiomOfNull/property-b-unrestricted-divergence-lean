import Barrier.Contest

noncomputable section
namespace Barrier.Arena
open Finset ErdosAsymptotic.Exchange ErdosAsymptotic.Colour
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

variable {A : Arena V I} {c : Bool} {f : A.Assignment c} {b : I} {s j : ℕ}

def Qualifies (f : A.Assignment c) (b : I) (s j : ℕ) :=
  j ≤ (group (A.edge b) (A.time c) (s+j*A.step)).card ∧
  ∀ i, f.dest i ∈ group (A.edge b) (A.time c) (s+j*A.step) →
    ∃ v ∈ (A.edge i.val).erase (f.dest i), s-j*A.step < A.time c v

/-- A bad blocked top-two configuration has an early position among
the two latest positions and a blocked position among them. -/
def Jam (A : Arena V I) (c : Bool) (T : ℕ) :=
  ∃ i : A.Job c, ∃ x y, x ∈ A.edge i.val ∧ y ∈ A.edge i.val ∧
    topTwo i x ∧ topTwo i y ∧ A.time c x ≤ T ∧ A.blocked c y

def Collision (t : V → ℕ) (a u : ℕ) :=
  ∃ x y, a < t y ∧ t y ≤ u ∧ x ≠ y ∧ t x = t y

theorem contest {T : ℕ} (h : Failed A c f b) (hj : 100 ≤ j) (hj' : j ≤ A.J)
    (hc : s+j*A.step ≤ A.cut c) (ht : s+j*A.step ≤ T)
    (hg : Qualifies f b s j)
    (hjams : ¬ A.Jam c T) (hties : ¬ Collision (A.time c) (s-j*A.step) (A.cut c))
    (hsingle : ∀ i, f.dest i ∈ group (A.edge b) (A.time c) (s+j*A.step) →
       A.edge i.val ∩ A.edge b = {f.dest i}) :
    ∃ y, Contest f b s j y := by
  have pick (i : A.Job c) : ∃ y, f.dest i ∈ group (A.edge b) (A.time c) (s+j*A.step) →
      A.edge i.val ∩ A.edge b = {f.dest i} ∧
      y ∈ (A.edge i.val).erase (f.dest i) ∧ s-j*A.step < A.time c y ∧
      (∀ v ∈ (A.edge i.val).erase (f.dest i), v ≠ y →
        A.time c v < A.time c y ∧ A.time c v ≤ A.time c (f.dest i)) ∧
      A.legal c i y ∧ A.last c i ≤ A.time c y + 2*j*A.step ∧
      A.last c i = max (A.time c (f.dest i)) (A.time c y) := by
    by_cases hm : f.dest i ∈ group (A.edge b) (A.time c) (s+j*A.step)
    case neg => exact ⟨f.dest i,fun hh => (hm hh).elim⟩
    obtain ⟨w,hw,hw'⟩ := hg.2 i hm
    obtain ⟨y,hy,hy'⟩ := exists_max_image _ (A.time c) ⟨w,hw⟩
    have hn := hw'.trans_le (hy' w hw)
    have hy₁ := (mem_erase.mp hy).2
    have hy₂ := (A.exactCut c y).mpr (i.property.2 y hy₁)
    have uniq (v) (hv : v ∈ (A.edge i.val).erase (f.dest i)) (hne : v ≠ y) :
        A.time c v < A.time c y :=
      lt_of_le_of_ne (hy' v hv) (fun he => hties ⟨v,y,hn,hy₂,hne,he⟩)
    obtain ⟨hx,_,_,z,hz,hzt,hz'⟩ := f.opt.valid i
    have top : z = f.dest i ∨ z = y := by
      by_cases e : z = f.dest i
      · exact Or.inl e
      right
      exact Classical.byContradiction fun hne => (uniq z (mem_erase.mpr ⟨e,hz⟩) hne).not_ge
        (hzt.symm ▸ below i hy₁)
    have ty : topTwo i y := by
      refine ⟨z,hz,hzt,fun v hv hne => ?_⟩
      by_cases e : v = f.dest i
      · have hzy := top.resolve_left (by exact fun h' => hne (e.trans h'.symm))
        rw [← hzy,hzt]; exact below i hv
      exact hy' v (mem_erase.mpr ⟨e,hv⟩)
    have hu := (mem_filter.mp hm).2
    have hfree : ¬ A.blocked c y := fun ha =>
      hjams ⟨i,f.dest i,y,hx,hy₁,⟨z,hz,hzt,hz'⟩,ty,hu.trans ht,ha⟩
    have hmax : A.last c i = max (A.time c (f.dest i)) (A.time c y) := by
      refine le_antisymm ?_ (max_le (below i hx) (below i hy₁))
      rw [← hzt]
      rcases top with e|e <;> rw [e]
      · exact le_max_left _ _
      exact le_max_right _ _
    have hdel : A.last c i ≤ A.time c y + 2*j*A.step := by
      rw [hmax,Nat.mul_assoc 2]
      omega
    refine ⟨y,fun _ => ⟨hsingle i hm,hy,hn,?_,⟨hy₁,hfree,?_,ty⟩,hdel,hmax⟩⟩
    · intro v hv he
      exact ⟨uniq v hv he,hz' v (mem_erase.mp hv).2
        (fun hvz => top.elim (fun e => (mem_erase.mp hv).1 (hvz.trans e))
          (fun e => he (hvz.trans e)))⟩
    exact hdel.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hj')) _)
  choose y hy using pick
  refine ⟨y,hj,hg.1,fun x hx => ?_,hy⟩
  obtain ⟨hx₁,hx₂⟩ := mem_filter.mp hx
  exact h.used x hx₁ ((A.exactCut _ _).mp (hx₂.trans hc))

end Barrier.Arena
