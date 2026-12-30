import Barrier.TerminalSum
import Barrier.LevelCount

noncomputable section
namespace Barrier.Close
open Rows Factory Finset ErdosAsymptotic.Grid Real Restrict ShortCut Arena
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
    {S : Board V I} {q : Rates} {rows : Bool → Finset I} {c : Bool}
    {n k U T R t u w j s J l : ℕ} [NeZero (size n k)] {A η X B g : ℝ}

open Deep ErdosAsymptotic.Colour

def ending (G : Arena V I) (m : ℕ) :=
  ∃ c, ∃ i ∈ G.rows (!c), ∃ s, 0 < s ∧ s ≤ G.cut c ∧ G.startAt c s i ∧
    s+4*m*G.step ≤ G.cut c ∧ G.TerminalTest c i s (G.finalLevel c s)

def leftEnd (S : Board V I) (rows : Bool → Finset I) (c : Bool) (n k U T R J : ℕ)
    (x : V → Fin (size n k)) :=
  ∃ e ∈ rows c, filled (sys S rows c n k U T R) (S.edge e) (2*J*(100*k)) (reflect c x)

def endBlock (S : Board V I) (rows : Bool → Finset I) (c : Bool)
    (n k U T R t j : ℕ) (f : Bool) (x : V → Fin (size n k)) :=
  ∃ s ∈ lastSet t j (100*k) f, ∃ i ∈ rows (!c),
      endAt S rows c n k U T R s j f i (reflect c x)

variable {T₀ : ℕ} (h₀ : Fits n k U T₀ R) (hi : Bool → ℕ)
  (hsum : hi true + hi false = 2*cut k U)

theorem route (S : Board V I) (rows : Bool → Finset I) (T : ℕ)
    {m : ℕ} (hm : m ≤ J) (ht : ∀ c, hi c ≤ 24*J*(100*k))
    (x : V → Fin (size n k)) (hx : ending (game S rows h₀ hi hsum J x) m) :
    (∃ c ∈ univ, leftEnd S rows c n k U T R J x) ∨
    ∃ j ∈ Icc m J, ∃ c ∈ univ, ∃ f ∈ univ, endBlock S rows c n k U T R (hi c) j f x := by
  obtain ⟨c,i,hi',s,hs,_,hmin,hd,hp⟩ := hx
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  let M := sys S rows c n k U T R
  let y := reflect c x
  let G := game S rows h₀ hi hsum J x
  let j := G.finalLevel c (s+1)
  obtain ⟨hj,hu,hz,hm'⟩ := shortest (s:=s) (j:=j)
    (Nat.mul_pos (by decide : 0 < 100) h₀.fine) hm hd (ht c) rfl
  have hmin' : minAt M (S.edge i) (s+1) y := hmin
  have contact' (v e) (hv : v ∈ S.edge i) (he : e ∈ rows c)
      (hc : S.edge e ∩ S.edge i = {v}) : (v,e) ∈ pairs M (S.edge i) :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hv,he⟩,hc⟩
  rcases hp with ⟨hg,v,hv,hs,e,he,hc,a,_,ha,hp⟩|⟨v,hv,e,he,hc,hp⟩
  · right
    have hmem : s ∈ lastSet (hi c) j (100*k) true := by
      refine mem_filter.mpr ⟨hm',hu,?_⟩
      simp [quota]
    refine ⟨j,hj,c,mem_univ _,true,mem_univ _,s,hmem,i,hi',(v,e),contact' v e hv he hc,?_⟩
    change witness M (S.edge i) (S.edge e) v s j (quota j true) (before s j (100*k) true) y
    simp only [before,quota,ite_true,Nat.sub_self,zero_mul,Nat.sub_zero]
    refine ⟨⟨hmin',?_,?_⟩,?_,a,fun z hza hn => hp z (mem_sdiff.mp hza).1 hn⟩
    · have h₁ : (group (S.edge i) (stamp M y) (s+1+j*(100*k))).card < j := hg
      refine le_trans (card_le_card ?_) h₁.le
      intro z hzz
      obtain ⟨ha,hb⟩ := mem_filter.mp hzz
      exact mem_filter.mpr ⟨ha,hb.trans (Nat.add_le_add_right (Nat.le_succ _) _)⟩
    · intro z hm
      rw [mem_singleton.mp hm,show stamp M y v = s+1 from hs];omega
    intro z hza
    change stamp M y z ≤ s+1+reach j*(100*k)
    by_cases hn : z = a
    · subst z;exact (le_trans ha (min_le_left _ _)).trans (hz.trans (Nat.add_le_add_right (Nat.le_succ _) _))
    exact (show stamp M y z ≤ s+1 from hp z (mem_sdiff.mp hza).1 hn).trans (by omega)
  have hv' : v ∈ S.edge i ∧ stamp M y v ≤ s+1+j*(100*k) := mem_filter.mp hv
  have hh (z) (hz : z ∈ (S.edge e).erase v) : stamp M y z ≤ s+1-j*(100*k) := hp z hz
  by_cases hb : j*(100*k) ≤ s+1
  · right
    have hmem : s ∈ lastSet (hi c) j (100*k) false := by
      exact mem_filter.mpr ⟨hm',hu,by simpa [quota] using hb⟩
    refine ⟨j,hj,c,mem_univ _,false,mem_univ _,s,hmem,i,hi',(v,e),contact' v e hv'.1 he hc,?_⟩
    change witness M (S.edge i) (S.edge e) v s j (quota j false) (before s j (100*k) false) y
    simp only [witness,before,quota,Bool.false_eq_true,ite_false,Nat.sub_zero,zero_mul,Nat.add_zero]
    have h₁ (z) (hz : z ∈ S.edge e \ S.edge i) : stamp M y z ≤ s+1-j*(100*k) :=
      hh z (mem_erase.mpr ⟨fun eq => (mem_sdiff.mp hz).2 (eq ▸ hv'.1),(mem_sdiff.mp hz).1⟩)
    exact ⟨⟨hmin',empty_previous hmin',fun z hz => (mem_singleton.mp hz).symm ▸ hv'.2⟩,
      fun z hz => (h₁ z hz).trans (Nat.le_add_right _ _),v,fun z hz _ => h₁ z hz⟩
  left
  refine ⟨c,mem_univ _,e,he,?_⟩
  intro z hz
  change stamp M y z ≤ 2*J*(100*k)
  by_cases hn : z = v
  · subst z
    have := Nat.mul_le_mul_right (100*k) (mem_Icc.mp hj).2
    rw [Nat.mul_assoc];omega
  have := hh z (mem_erase.mpr ⟨hn,hz⟩);omega

end Barrier.Close
