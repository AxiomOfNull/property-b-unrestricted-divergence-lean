module
public import Asymptotic.Colour

@[expose] public section
namespace ErdosAsymptotic.Colour
open Finset Exchange
variable {V : Type} [DecidableEq V] [Fintype V] {H : Finset (Finset V)} {B : Finset V}
  {a b J s j step : ℕ} {t : V → ℕ}
  {cost : V → ℕ} {f : Row H t a b → V}

/-- Any failed edge is interior and the points through the largest group are used. -/
theorem failure (bad : ¬ PropertyB H) (hs : 0 < step)
    (lo : ∀ A ∈ H, ∃ y ∈ A, a + 30*J*step < t y)
    (hi : ∀ A ∈ H, ∃ y ∈ A, t y + 20*J*step ≤ b)
    (opt : Best J step cost f) :
    ∃ B ∈ H, ∃ x ∈ B, (∀ y ∈ B, t x ≤ t y) ∧
      a + 20*J*step < t x ∧ t x + 20*J*step ≤ b ∧
      ∀ z ∈ group B t (t x+J*step), 0 < cost z := by
  let col := fun x => if b < t x ∨ 0 < cost x then (1 : Fin 2) else 0
  have red (A : Finset V) (h : A ∈ H) : ∃ x ∈ A, col x = 1 := by
    obtain ⟨y,hy,hy'⟩ := lo A h
    obtain ⟨z,hz,hz'⟩ := exists_max_image A t ⟨y,hy⟩
    by_cases hb : b < t z
    · exact ⟨z,hz,ite_eq_left (.inl hb)⟩
    let r : Row H t a b := ⟨A,z,h,hz,hz',by have := hz' y hy; omega,le_of_not_gt hb⟩
    have hp := opt.paid r
    unfold priceAt at hp
    exact ⟨f r,(opt.valid r).1,ite_eq_left (.inr (by omega))⟩
  have no : ∃ B ∈ H, ∀ x ∈ B, col x ≠ 0 := by
    by_contra! hn
    apply bad
    refine ⟨col,fun A h i => ?_⟩
    fin_cases i
    · exact hn A h
    · exact red A h
  obtain ⟨B,hB,h⟩ := no
  obtain ⟨y,hy,hy'⟩ := hi B hB
  obtain ⟨x,hx,hmin⟩ := exists_min_image B t ⟨y,hy⟩
  have hu : t x + 20*J*step ≤ b := by have := hmin y hy; omega
  have used (z : V) (hz : z ∈ B) (hz' : t z ≤ b) : 0 < cost z := by
    by_contra hn
    exact h z hz (ite_eq_right (not_or.mpr ⟨not_lt.mpr hz',hn⟩))
  obtain ⟨r,hr⟩ := used_has_row opt x (used x hx (by omega))
  have bound := (opt.valid r).2.2.1
  rw [hr] at bound
  obtain ⟨z,hz,hz'⟩ := lo _ r.pos
  have hmax := r.top z hz
  rw [show 2*J*step = 2*(J*step) by ring] at bound
  rw [show 30*J*step = 30*(J*step) by ring] at hz'
  rw [show 20*J*step = 20*(J*step) by ring] at hu ⊢
  refine ⟨B,hB,x,hx,hmin,by omega,hu,fun z hz => ?_⟩
  obtain ⟨hb,ht⟩ := mem_filter.mp hz
  exact used z hb (by omega)

def Terminal (H : Finset (Finset V)) (B : Finset V) (t : V → ℕ)
    (s J step : ℕ) : Prop :=
  ((group B t (s+J*step)).card < J ∧ ∃ x ∈ B, t x = s ∧ ∃ S ∈ tails H B x,
    ∃ y, t y ≤ s+3*J*step ∧ ∀ z ∈ S, z ≠ y → t z ≤ s) ∨
  ∃ x ∈ group B t (s+J*step), ∃ S ∈ tails H B x, ∀ z ∈ S, t z ≤ s-J*step

def Good (f : Row H t a b → V) (B : Finset V) (s step j : ℕ) : Prop :=
  j ≤ (group B t (s+j*step)).card ∧
  ∀ r, f r ∈ group B t (s+j*step) →
    ∃ z ∈ r.edge.erase (f r), s-j*step < t z

omit [Fintype V] [DecidableEq V] in
theorem grow (hj : j ≤ J) :
    group B t (s+j*step) ⊆ group B t (s+J*step) := by
  intro z hz
  obtain ⟨hb,ht⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hb,ht.trans (Nat.add_le_add_left (Nat.mul_le_mul_right step hj) _)⟩

theorem extract (opt : Best J step cost f) (inj : Function.Injective t)
    (hs : 0 < step) (lo : a + 20*J*step < s)
    (hj : 10 ≤ j) (hJ : j ≤ J) (good : Good f B s step j)
    (used : ∀ z ∈ group B t (s+j*step), 0 < cost z)
    (tail : ∀ r, f r ∈ group B t (s+j*step) → r.edge.erase (f r) ∈ tails H B (f r))
    (r₀ : Row H t a b) (h₀ : f r₀ ∈ group B t (s+j*step))
    (I : Bool) (first : I = true → t (f r₀) = s)
    (prev : I = false → ∀ z ∈ r₀.edge.erase (f r₀), t z ≤ s-(j-1)*step) :
    ∃ L Y, Triple H B t s j step I L Y := by
  have pick (r : Row H t a b) : ∃ y, f r ∈ group B t (s+j*step) →
      y ∈ r.edge.erase (f r) ∧ s-j*step < t y ∧
      (∀ z ∈ r.edge.erase (f r), t z ≤ t y) ∧
      legal J step r y ∧ t r.last ≤ t y + 2*j*step ∧
      (∀ z ∈ r.edge.erase (f r), z ≠ y → t z ≤ t (f r)) := by
    by_cases hr : f r ∈ group B t (s+j*step)
    · obtain ⟨w,hw,hw'⟩ := good.2 r hr
      obtain ⟨y,hy,ht⟩ := exists_max_image _ t ⟨w,hw⟩
      have ge := hw'.trans_le (ht w hw)
      have hj' := Nat.mul_le_mul_right step hJ
      have lf := (mem_filter.mp hr).2
      have ym := (mem_erase.mp hy).2
      have top : r.last = f r ∨ r.last = y := by
        by_cases e : r.last = f r
        · exact .inl e
        exact .inr (inj (le_antisymm (ht _ (mem_erase.mpr ⟨e,r.mem⟩)) (r.top y ym)))
      have delay : t r.last ≤ t y + 2*j*step := by
        rw [Nat.mul_assoc]
        rcases top with e|e <;> rw [e] <;> omega
      rw [Nat.mul_assoc 20] at lo
      refine ⟨y,fun _ => ⟨hy,ge,ht,⟨ym,by omega,?_,?_⟩,delay,?_⟩⟩
      · rw [Nat.mul_assoc 2] at delay ⊢
        omega
      · intro z hz hn
        by_cases e : z = f r
        · rcases top with eq|eq
          · exact (hn (e.trans eq.symm)).elim
          · rw [← eq]; exact r.top _ hz
        exact ht z (mem_erase.mpr ⟨e,hz⟩)
      · intro z hz hn
        exact (opt.valid r).2.2.2 z (mem_erase.mp hz).2 (by
          rcases top with e|e <;> rw [e]
          · exact (mem_erase.mp hz).1
          · exact hn)
    exact ⟨r.last,fun h => (hr h).elim⟩
  choose y hy using pick
  obtain ⟨r₁,r₂,h0,h1,h2,l1,l2,l3,y1,y2,y3⟩ :=
    Exchange.triple opt hs j hj _ good.1 used y (fun r h =>
      ⟨(hy r h).2.2.2.1,(hy r h).2.2.2.2.1⟩) r₀ h₀
  let R : Fin 3 → Row H t a b := ![r₀,r₁,r₂]
  have mem (i : Fin 3) : f (R i) ∈ group B t (s+j*step) := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have yi : Function.Injective (y ∘ R) := by
    intro i k
    fin_cases i <;> fin_cases k <;> simp [R,y1,y2,y3,y1.symm,y2.symm,y3.symm]
  refine ⟨f ∘ R,y ∘ R,?_,yi,mem,first,?_,?_⟩
  · intro i k
    fin_cases i <;> fin_cases k <;> simp [R,l1,l2,l3,l1.symm,l2.symm,l3.symm]
  · intro i
    obtain ⟨hm,ge,ht,_,_,he⟩ := hy (R i) (mem i)
    refine ⟨_,tail _ (mem i),hm,ge,fun z hz hn =>
      lt_of_le_of_ne (ht z hz) (fun e => hn (inj e)),he,?_⟩
    rintro rfl hf
    exact prev hf _ hm
  · intro ι p hl
    have hl' (i : ι) : (R (p i)).last = y (R (p i)) := by
      have m := (mem_erase.mp (hy _ (mem (p i))).1).2
      by_contra hn
      have := (opt.valid _).2.2.2 _ m (Ne.symm hn)
      exact (not_le.mpr (hl i)) (this.trans (mem_filter.mp (mem (p i))).2)
    refine ⟨fun i => (mem_filter.mp (mem (p i))).2,_,Row.edge,Row.last,_,_,_,R ∘ p,opt,
      self_legal J step,Row.mem,fun r => (opt.valid r).2.2.2,
      fun i r e => ?_,fun _ => rfl,?_,?_⟩
    · change f r = f (R (p i)) at e
      simp only [Function.comp_apply]
      rw [← e]; exact tail _ (e.symm ▸ mem (p i))
    · intro i; simp only [Function.comp_apply,hl']; exact hl i
    · intro i k e; apply p.injective; apply yi
      simpa only [Function.comp_apply,hl'] using e

/-- The two endpoint exclusions and the double-overlap exclusion suffice.
The first qualifying step and the assignment can both depend on every rank. -/
theorem stop (bad : ¬ PropertyB H) (inj : Function.Injective t)
    (hs : 0 < step) (hJ : 10 ≤ J)
    (lo : ∀ A ∈ H, ∃ y ∈ A, a + 30*J*step < t y)
    (hi : ∀ A ∈ H, ∃ y ∈ A, t y + 20*J*step ≤ b)
    (clean : ∀ B ∈ H, ∀ x ∈ B, (∀ y ∈ B, t x ≤ t y) →
      a + 20*J*step < t x → t x + 20*J*step ≤ b →
      ∀ A ∈ H, (∀ z ∈ A, t z ≤ t x + 3*J*step) → (A ∩ B).card ≤ 1) :
    ∃ B ∈ H, ∃ x ∈ B, (∀ y ∈ B, t x ≤ t y) ∧
      a + 20*J*step < t x ∧ t x + 20*J*step ≤ b ∧
      (Terminal H B t (t x) J step ∨
        ∃ j, 10 ≤ j ∧ j ≤ J ∧ ∃ I L Y, Triple H B t (t x) j step I L Y ∧
          (I = true → j = 10 ∨ (group B t (t x+(j-1)*step)).card < j-1)) := by
  classical
  obtain ⟨c,g,opt⟩ := optimizer H t a b J step
  obtain ⟨B,hB,x,hx,hmin,hl,hu,used⟩ := failure bad hs lo hi opt
  refine ⟨B,hB,x,hx,hmin,hl,hu,?_⟩
  have bound (r) (hr : g r ∈ group B t (t x+J*step)) :
      t r.last ≤ t x + 3*J*step := by
    have ht := (mem_filter.mp hr).2
    have hd := (opt.valid r).2.2.1
    rw [Nat.mul_assoc 2] at hd
    rw [Nat.mul_assoc 3]
    omega
  have tail (r) (hr : g r ∈ group B t (t x+J*step)) :
      r.edge.erase (g r) ∈ tails H B (g r) := by
    have hc := clean B hB x hx hmin hl hu r.edge r.pos (fun z hz =>
      (r.top z hz).trans (bound r hr))
    have hm : g r ∈ r.edge ∩ B := mem_inter.mpr ⟨(opt.valid r).1,(mem_filter.mp hr).1⟩
    have e : r.edge ∩ B = {g r} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hm) (by simpa using hc)).symm
    exact mem_image.mpr ⟨r.edge,mem_filter.mpr ⟨r.pos,e⟩,rfl⟩
  obtain ⟨r₀,he⟩ := used_has_row opt x (used x (mem_filter.mpr ⟨hx,Nat.le_add_right _ _⟩))
  have mem (n : ℕ) : g r₀ ∈ group B t (t x+n*step) := by
    rw [he]; exact mem_filter.mpr ⟨hx,Nat.le_add_right _ _⟩
  by_cases final : Good g B (t x) step J
  · right
    have ex : ∃ j, 10 ≤ j ∧ Good g B (t x) step j := ⟨J,hJ,final⟩
    let j := Nat.find ex
    have hj : j ≤ J := Nat.find_min' ex ⟨hJ,final⟩
    obtain ⟨hj',hg⟩ : 10 ≤ j ∧ Good g B (t x) step j := Nat.find_spec ex
    refine ⟨j,hj',hj,?_⟩
    have ext := extract opt inj hs hl hj' hj hg (fun z h => used _ (grow hj h))
      (fun r h => tail _ (grow hj h))
    by_cases small : j = 10 ∨ (group B t (t x+(j-1)*step)).card < j-1
    · obtain ⟨L,Y,h⟩ := ext r₀ (mem j) true (by simp [he]) (by simp)
      exact ⟨true,L,Y,h,fun _ => small⟩
    push Not at small
    have prev : ¬ Good g B (t x) step (j-1) :=
      fun h => Nat.find_min ex (m := j-1) (show j-1 < j by omega) ⟨by omega,h⟩
    unfold Good at prev
    rw [and_iff_right small.2] at prev
    push Not at prev
    obtain ⟨r,hr,hp⟩ := prev
    obtain ⟨L,Y,h⟩ := ext r (grow (Nat.sub_le j 1) hr) false (by simp) (fun _ => hp)
    exact ⟨false,L,Y,h,by simp⟩
  left
  unfold Good at final
  by_cases h : (group B t (t x+J*step)).card < J
  · left
    refine ⟨h,g r₀,(mem_filter.mp (mem J)).1,by rw [he],_,tail _ (mem J),
      r₀.last,bound _ (mem J),fun z hz hn => ?_⟩
    simpa [he] using (opt.valid r₀).2.2.2 z (mem_erase.mp hz).2 hn
  rw [and_iff_right (le_of_not_gt h)] at final
  push Not at final
  obtain ⟨r,hr,hp⟩ := final
  exact .inr ⟨g r,hr,_,tail _ hr,hp⟩

end ErdosAsymptotic.Colour