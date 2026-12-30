module
public import Asymptotic.Triple
public import Asymptotic.Pattern

@[expose] public section
noncomputable section
namespace ErdosAsymptotic.Colour
open Finset Grid Trial Late Distance
variable {V : Type} [Fintype V] [DecidableEq V]
  {H : Finset (Finset V)} {B : Finset V} {w n s j step : ℕ} {I : Bool}

/-- Keep the entire original edge as index. The tail alone may not determine its label. -/
def partners (H : Finset (Finset V)) (B : Finset V) :=
  H.filter (fun A => (A ∩ B).card = 1)

def tail (B A : Finset V) : Finset (Outside B) :=
  univ.filter fun x => x.val ∈ A

def name (B : Finset V) (a : B) (A : Finset V) : B := by
  classical
  exact if h : ∃ x : B, A ∩ B = {x.val} then h.choose else a

omit [Fintype V] in
theorem name_eq {A : Finset V} {x : B} (he : A ∩ B = {x.val}) (a : B) :
    name B a A = x := by
  have h : ∃ x : B, A ∩ B = {x.val} := ⟨x,he⟩
  unfold name
  rw [dite_eq_left h]
  exact Subtype.ext (singleton_inj.mp (h.choose_spec.symm.trans he))

theorem tail_width {k : ℕ} (hk : 0 < k) (hu : Uniform k H)
    (A : Finset V) (ha : A ∈ partners H B) :
    ((tail B A).card : ℝ) = k-1 := by
  obtain ⟨hA,hi⟩ := mem_filter.mp ha
  have he : (tail B A).image Subtype.val = A \ B := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact mem_sdiff.mpr ⟨(mem_filter.mp hy).2,y.property⟩
    · intro hx
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
      exact mem_image.mpr ⟨⟨x,h₂⟩,mem_filter.mpr ⟨mem_univ _,h₁⟩,rfl⟩
  rw [← card_image_of_injective _ Subtype.val_injective, he]
  have hn := card_sdiff_add_card_inter A B
  rw [hu A hA,hi] at hn
  rw [show (A \ B).card = k-1 by omega,Nat.cast_sub hk,Nat.cast_one]

omit [Fintype V] in
theorem read_stamp (S : Finset (Outside B)) (b : B → Fin n) (a : Outside B → Fin w)
    (p : Outside B) :
    stamped B b S (fun x => a x.val) p.val = if p ∈ S then tick (a p) else w+1 := by
  by_cases hp : p ∈ S <;> simp [stamped,p.property,hp]

theorem stamp_to_triple (S : Finset (Outside B)) (b : B → Fin n) (a : Outside B → Fin w)
    (hw : w = s+j*step+step) (X : Fin 3 → B) (σ : Equiv.Perm B)
    (h : ShortTriple H B (fun i => (σ (X i)).val) s j step I
      (stamped B b S (fun x => a x.val))) :
    triple ((partners H B).filter fun A => tail B A ⊆ S) (tail B) (name B (X 0)) X
      (s-j*step) (cutoff s j step I) a σ := by
  let t := stamped B b S (fun x => a x.val)
  have ht (p : Outside B) (hp : t p.val ≤ w) : p ∈ S ∧ tick (a p) = t p.val := by
    unfold t at hp ⊢
    rw [read_stamp] at hp ⊢
    split at hp
    · rename_i he; exact ⟨he,by rw [ite_eq_left he]⟩
    · omega
  obtain ⟨Y,hY,hp⟩ := h
  have pick (i : Fin 3) : ∃ A ∈ H, A ∩ B = {(σ (X i)).val} ∧ Y i ∈ A.erase (σ (X i)).val ∧
      s-j*step < t (Y i) ∧ ∀ x ∈ A.erase (σ (X i)).val, x ≠ Y i →
        t x < t (Y i) ∧ (i = 0 → t x ≤ cutoff s j step I) := by
    obtain ⟨_,P,hP,hm,hd,hq⟩ := hp i
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hP
    exact ⟨A,(mem_filter.mp ha).1,(mem_filter.mp ha).2,hm,hd,hq⟩
  choose f hf he hm hd hq using pick
  have out (i : Fin 3) : Y i ∉ B := by
    intro hy
    have hy' := mem_inter.mpr ⟨(mem_erase.mp (hm i)).2,hy⟩
    rw [he i] at hy'
    exact (mem_erase.mp (hm i)).1 (mem_singleton.mp hy')
  let y := fun i => (⟨Y i,out i⟩ : Outside B)
  have hy (i : Fin 3) : t (Y i) ≤ w := (hp i).1.trans_eq hw.symm
  have top (i) := (ht (y i) (hy i)).2
  have mem (i : Fin 3) (x : Outside B) (hx : x ∈ tail B (f i)) :
      x.val ∈ (f i).erase (σ (X i)).val :=
    mem_erase.mpr ⟨fun eq => x.property (eq.symm ▸ (σ (X i)).property),(mem_filter.mp hx).2⟩
  have read (i : Fin 3) (x : Outside B) (hx : x ∈ tail B (f i)) :
      x ∈ S ∧ tick (a x) = t x.val := by
    apply ht
    by_cases hn : x.val = Y i
    · rw [hn]; exact hy i
    exact ((hq i _ (mem i x hx) hn).1.le.trans (hy i))
  refine ⟨f,y,fun _ _ eq => hY (congrArg Subtype.val eq),?_,?_⟩
  · refine le_trans (card_le_card (t := {y 0}) ?_) (by simp)
    intro x hx
    obtain ⟨hm',hh⟩ := mem_filter.mp hx
    apply mem_singleton.mpr
    by_contra hn
    have hc := (hq 0 _ (mem 0 x hm') (fun he => hn (Subtype.ext he))).2 rfl
    exact hh.not_ge ((read 0 x hm').2.le.trans hc)
  · intro i
    refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hf i,by rw [he i,card_singleton]⟩,
      fun x hx => (read i x hx).1⟩,(name_eq (he i) _).symm,
      mem_filter.mpr ⟨mem_univ _,(mem_erase.mp (hm i)).2⟩,?_,?_⟩
    · rw [top]; exact hd i
    intro x hx hn
    rw [(read i x hx).2, top]
    exact (hq i _ (mem i x hx) (fun eq => hn (Subtype.ext eq))).1

end ErdosAsymptotic.Colour
