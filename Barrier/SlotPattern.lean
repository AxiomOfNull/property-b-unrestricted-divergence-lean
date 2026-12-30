import Barrier.LongSlot

noncomputable section
namespace Barrier.Rows
open Finset ErdosAsymptotic.Grid
open scoped Classical
variable {V R ι : Type} [Fintype V] [DecidableEq V] {D : ℕ} [NeZero D]
    (M : System V (Fin D) R) (F : Finset V)

variable (d u g : ℕ) (h : ι → ℕ) (a : ι → V)
def Long (x : V → Fin D) :=
  ∃ v : ι → V, Function.Injective v ∧ ∀ i, TicketAt M F d (h i) u g (a i) (v i) x

def Pattern (T : ι → Prop) (x : V → Fin D) :=
  ∃ v : ι → V, Function.Injective v ∧ (∀ i, TicketAt M F d (h i) u g (a i) (v i) x) ∧
    ∀ i, T i ↔ u < stamp M x (v i)

def Plain (w : ℕ) (x : V → Fin D) :=
  ∃ v : ι → V, Function.Injective v ∧
    ∀ i, Peak M F d (h i) (a i) (v i) x ∧ stamp M x (v i) ≤ w

def menus (T : ι → Prop) (x : V → Fin D) (i : Subtype T) :=
  options M F (h i.val) u (a i.val) x

variable {M F d u g h a} {T K : ι → Prop} {x y : V → Fin D}

theorem Pattern.long (hy : box (fiber M F u x) y) (hh : ∀ i, h i ≤ u)
    (hp : Pattern M F d u g h a T y) :
    Adaptive (menus M F u h a T x)
      (fun k v z => M.time v z ≤ u+g*(160*k)) y := by
  obtain ⟨v,hi,ht,hl⟩ := hp
  have hs (i : Subtype T) := (ht i.val).2 ((hl i.val).mp i.property)
  choose W hw hw' using hs
  refine ⟨W,v ∘ Subtype.val,hi.comp Subtype.val_injective,hw,?_,?_⟩
  · intro i z hz
    have h₁ := hw' i z hz
    exact predict M F (hh _) (samePast M F hy) h₁.2.1 h₁.1
  exact fun i z hz => (hw' i z hz).2.2

theorem Pattern.plain (hy : box (fiber M F u x) y) (hd : d ≤ u) (hh : ∀ i, h i ≤ u)
    (hp : Pattern M F d u g h a T x)
    (hq : Quick (menus M F u h a T x) (fun v z => M.time v z ≤ u+g)
      (fun i : Subtype T => K i.val) y) :
    Plain M F d (fun i : Subtype K => h i.val) (fun i => a i.val) (u+g) y := by
  classical
  obtain ⟨v,hv,ht,hl⟩ := hp
  obtain ⟨p,hi,ha⟩ := hq
  let f := fun i : Subtype K => if e : T i.val then p ⟨⟨i.val,e⟩,i.property⟩ else v i.val
  have keep (i : Subtype K) : Peak M F d (h i.val) (a i.val) (f i) y ∧
      stamp M y (f i) ≤ u+g ∧ (T i.val ↔ u < stamp M y (f i)) := by
    dsimp [f]
    split
    case isTrue e =>
      let b : {t : Subtype T // K t.val} := ⟨⟨i.val,e⟩,i.property⟩
      have hp := hit_option M F hd (hh _) hy (ha b).1
      exact ⟨hp.1,(ha b).2,fun _ => hp.2,fun _ => e⟩
    case isFalse e =>
      have hp := fixed_peak M F hy (ht i.val).1 (le_of_not_gt (mt (hl _).mpr e))
      exact ⟨hp.1,hp.2.trans (Nat.le_add_right _ _),iff_of_false e (not_lt_of_ge hp.2)⟩
  refine ⟨f,?_,fun i => ⟨(keep i).1,(keep i).2.1⟩⟩
  intro i j e
  have ht' := (keep i).2.2.trans ((congrArg (fun v => u < stamp M y v) e).to_iff.trans
    (keep j).2.2.symm)
  apply Subtype.ext
  by_cases hi' : T i.val
  · have hj' := ht'.mp hi'
    simp only [f,dif_pos hi',dif_pos hj'] at e
    exact congrArg (fun k => k.val.val) (hi e)
  have hj' := mt ht'.mpr hi'
  simp only [f,dif_neg hi',dif_neg hj'] at e
  exact hv e

end Barrier.Rows
