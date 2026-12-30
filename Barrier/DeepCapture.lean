import Barrier.DeepPrice

noncomputable section
namespace Barrier.Deep
open Rows Factory Finset ErdosAsymptotic.Grid Real Restrict ShortCut
open scoped Classical

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
    (S : Board V I) (q : Rates) (rows : Bool → Finset I) (c : Bool)
    {n k U T R t u w : ℕ} [NeZero (size n k)] {a A η X B g : ℝ}




def cell (n k U T R t u : ℕ) (x : V → Fin (size n k)) :=
  let M := run n k U R S (rows (!c)) (span k U T) 0
  ∃ i ∈ rows c, ∃ y ∈ pairs M (S.edge i),
    cover M (S.edge i) (S.edge y.2) y.1 (t-u*(100*k)-100*k) (t-u*(100*k)) t x

def initial (n k U T R t : ℕ) (x : V → Fin (size n k)) :=
  let M := run n k U R S (rows c) (span k U T) 0
  ∃ i ∈ rows c, pen M (S.edge i) 0 t x

theorem slice {m y : ℕ} (hk : 0 < k) (hm : w ≤ t-m*(100*k)) (hy : 0 < y) (hm' : m*(100*k) ≤ t) :
    ∃ u ∈ Icc m (t/(100*k)), t-u*(100*k)-100*k < y ∧
      (w ≤ t-u*(100*k) ∨ y ≤ t-u*(100*k)) := by
  let a := 100*k
  have ha : 0 < a := by unfold a;positivity
  let j := (t-y)/a
  have h₀ : t-y < (j+1)*a := (Nat.div_lt_iff_lt_mul ha).mp (by change j < j+1;omega)
  have h₁ : j*a ≤ t-y := Nat.div_mul_le_self _ _
  have hh : w ≤ t-m*a := hm
  change m*a ≤ t at hm'
  change ∃ u ∈ Icc m (t/a), t-u*a-a < y ∧ (w ≤ t-u*a ∨ y ≤ t-u*a)
  rw [Nat.add_mul,one_mul] at h₀
  by_cases he : j ≤ m
  · have := Nat.mul_le_mul_right a he
    exact ⟨m,mem_Icc.mpr ⟨le_rfl,(Nat.le_div_iff_mul_le ha).mpr hm'⟩,by omega,Or.inl hh⟩
  have h₂ : 0 < j*a := Nat.mul_pos (by omega) ha
  exact ⟨j,mem_Icc.mpr ⟨by omega,(Nat.le_div_iff_mul_le ha).mpr (by omega)⟩,by omega,Or.inr (by omega)⟩

open Arena
theorem capture (h : Fits n k U T R) (hi : Bool → ℕ) (sum : hi true + hi false = 2*cut k U)
    (m J : ℕ) (hm : m*(100*k) ≤ hi c) (x : V → Fin (size n k))
    (hj : (game S rows h hi sum J x).Jam c (hi c - m*(100*k))) :
    initial S rows c n k U T R (hi c) (reflect c x) ∨
    ∃ u ∈ Icc m (hi c/(100*k)), cell S rows c n k U T R (hi c) u (reflect c x) := by
  let G := game S rows h hi sum J x
  let M := run n k U R S (rows c) (span k U T) 0
  obtain ⟨i,v,y,hv,hy,h₁,h₂,hv',j,hj,hy',hblock⟩ := hj
  have hf : filled M (S.edge i.val) (hi c) (reflect c x) :=
    fun z hz => (G.exactCut c z).mpr (i.property.2 z hz)
  have hp (z) (hz : topTwo i z) (b) (hb : G.time c z ≤ b) :
      pen M (S.edge i.val) b (hi c) (reflect c x) := by
    obtain ⟨w,_,_,hw⟩ := hz
    exact ⟨hf,w,fun a ha hne => (hw a ha hne).trans hb⟩
  by_cases he : 0 < G.time c y
  · obtain ⟨u,hu,ht,hp'⟩ := slice h.fine hv' he hm
    have heq : S.edge j ∩ S.edge i.val = {y} := by
      ext z
      constructor
      · intro hz
        obtain ⟨hz,hz'⟩ := mem_inter.mp hz
        exact mem_singleton.mpr (by_contra fun hn => hblock z hz hn (i.property.2 z hz'))
      intro hz;rw [mem_singleton.mp hz];exact mem_inter.mpr ⟨hy',hy⟩
    refine Or.inr ⟨u,hu,i.val,i.property.1,(y,j),
      mem_filter.mpr ⟨mem_product.mpr ⟨hy,hj⟩,heq⟩,⟨ht,hf y hy⟩,
      hp'.elim (hp v h₁ _) (hp y h₂ _),?_⟩
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
    exact lt_of_not_ge fun hh => hblock z hz (fun he => hz' (he.symm ▸ hy)) ((G.exactCut c z).mp hh)
  exact Or.inl ⟨i.val,i.property.1,hp y h₂ 0 (le_of_not_gt he)⟩

end Barrier.Deep
