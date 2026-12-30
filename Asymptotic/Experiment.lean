module
public import Asymptotic.RankMask
public import Asymptotic.Split
public import Asymptotic.Witness

@[expose] public section
noncomputable section
namespace ErdosAsymptotic.Trial
open Finset Late Grid Exchange
variable {V ι : Type} [DecidableEq V] [Fintype V]

def clip (u : ℕ) (t : V → ℕ) (x : V) := min (t x) (u+1)

/-- Late slots only. The active rows and the entire optimum may depend on
the full outcome. The other points of a row assigned to its penultimate
point are no later than that point, with the exception of the last. -/
def Assigned (T : ι → Finset (Finset V)) (label : ι → V)
    (u step : ℕ) (t : V → ℕ) : Prop :=
  (∀ i, t (label i) ≤ u) ∧
  ∃ (R : Type) (row : R → Finset V) (last : R → V)
    (ok : R → V → Prop) (cost : V → ℕ) (f : R → V) (pick : ι → R),
    Optimal ok (priceAt step t (fun r => t (last r))) cost f ∧
    (∀ r, ok r (last r)) ∧ (∀ r, last r ∈ row r) ∧
    (∀ r, ∀ y ∈ row r, y ≠ last r → t y ≤ t (f r)) ∧
    (∀ i r, f r = label i → (row r).erase (label i) ∈ T i) ∧
    (∀ i, f (pick i) = label i) ∧ (∀ i, u < t (last (pick i))) ∧
    Function.Injective (fun i => last (pick i))

/-- A short witness has a unique latest point after u. All other points
are by the label time. The event can be read at the second cutoff. -/
def Ordinary (T : ι → Finset (Finset V)) (label : ι → V)
    (u step : ℕ) (t : V → ℕ) : Prop :=
  (∀ i, t (label i) ≤ u) ∧
  ∃ rep : ι → V, Function.Injective rep ∧ ∀ i, u < t (rep i) ∧
    t (rep i) ≤ u + step ∧ ∃ S ∈ T i, rep i ∈ S ∧
      ∀ y ∈ S, y ≠ rep i → t y ≤ t (label i)

def past (label : ι → V) (u : ℕ) (a : V → ℕ) (i : ι) :=
  univ.filter fun x => a x ≤ a (label i) ∧ a x ≤ u

theorem prepare {T : ι → Finset (Finset V)} {label : ι → V}
    {u step m : ℕ} {t : V → ℕ} (A : Assigned T label u step t)
    {X : Type} [Fintype X] (v : X ↪ V) (z : X → Fin m)
    (clock : ∀ x, t (v x) = u + tick (z x))
    (live : ∀ i, ∀ S ∈ T i, ∀ x ∈ S, u < t x → ∃ y, v y = x) :
    Adaptive (candidates T (past label u (clip u t)) v) tick step z := by
  obtain ⟨hp,R,row,last,ok,cost,f,pick,opt,ho,hm,he,ht,hf,hl,hi⟩ := A
  have hx (i : ι) (r : R) (h : u < t (last r)) :
      last r ∈ (row r).erase (label i) := by
    refine mem_erase.mpr ⟨?_,hm r⟩
    exact fun e => (not_lt.mpr (hp i)) (e ▸ h)
  refine adaptive_of_optimal opt last ho (fun _ => rfl) label hp _ _ v z clock
    (fun i r hr h => live i _ (ht i r hr) _ (hx i r h) h) ?_ pick hf hl hi
  intro i r hr h
  refine ⟨_,ht i r hr,hx i r h,?_⟩
  intro y hy
  have hle := he r y (mem_erase.mp (mem_erase.mp hy).2).2 (mem_erase.mp hy).1
  rw [hr] at hle
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  have := hp i
  unfold clip
  omega

variable {B : Finset V} {u m : ℕ}
def join {n : ℕ} (B : Finset V) (b : B → Fin n) (a : Outside B → Fin n) : V → Fin n :=
  (Equiv.piEquivPiSubtypeProd (fun x => x ∈ B) (fun _ => Fin n)).symm (b,a)

def times (B : Finset V) (b : B → Fin (u+m)) (a : Outside B → Fin u ⊕ Fin m) : V → ℕ :=
  tick ∘ join B b (fun x => finSumFinEquiv (a x))

omit [Fintype V] in
theorem outside_time (b : B → Fin (u+m)) (a : Outside B → Fin u ⊕ Fin m)
    (x : Outside B) : times B b a x.val = tick (finSumFinEquiv (a x)) := by
  simp [times,join,Equiv.piEquivPiSubtypeProd,x.property]

omit [Fintype V] in
theorem fixed_clip (b : B → Fin (u+m)) (h : Outside B → Option (Fin u))
    (z y : Live h → Fin m) :
    clip u (times B b (fill h z)) = clip u (times B b (fill h y)) := by
  funext x
  by_cases hx : x ∈ B
  · simp [clip,times,join,Equiv.piEquivPiSubtypeProd,hx]
  let a : Outside B := ⟨x,hx⟩
  change clip u _ a.val = clip u _ a.val
  unfold clip
  rw [outside_time,outside_time]
  cases ha : h a with
  | some i =>
    have ee (r : Live h → Fin m) : fill h r a = Sum.inl i := by
      unfold fill
      split <;> simp_all
    rw [ee,ee]
  | none =>
    let j : Live h := ⟨a,ha⟩
    rw [fill_live h z j,fill_live h y j]
    simp [tick, Nat.add_assoc]

variable [Fintype ι]

/-- The early test sees exactly the ranks through u. Late rows may be
chosen by an optimum that sees every rank, including future ranks. -/
theorem conditional [NeZero m] {step : ℕ} (hs : step ≤ m)
    (small : Fintype.card ι ≤ 3) (b : B → Fin (u+m))
    (T : ι → Finset (Finset V)) (outside : ∀ i, ∀ S ∈ T i, Disjoint S B)
    (label : ι → V) (early : (V → ℕ) → Prop) :
    E (fun a : Outside B → Fin (u+m) =>
      let t := tick ∘ join B b a
      bit (early (clip u t) ∧ Assigned T label u step t)) ≤
    4800 ^ Fintype.card ι * E (fun a : Outside B → Fin (u+m) =>
      let t := tick ∘ join B b a
      bit (early (clip u t) ∧ Ordinary T label u step (clip (u+step) t))) := by
  let e := Equiv.arrowCongr (Equiv.refl (Outside B)) (finSumFinEquiv (m := u) (n := m))
  have liftE (F : (Outside B → Fin (u+m)) → ℝ) : E F = E (fun a => F (e a)) := by
    unfold E
    rw [← Equiv.sum_comp e F, Fintype.card_congr e]
  rw [liftE,liftE (fun a => bit (_ ∧ Ordinary _ _ _ _ _))]
  apply exposed_compare small hs
    (fun a => early (clip u (times B b a)) ∧ Assigned T label u step (times B b a))
    (fun a => early (clip u (times B b a)) ∧
      Ordinary T label u step (clip (u+step) (times B b a)))
  rintro h ⟨y,hy,ay⟩
  let v : Live h ↪ V := ⟨fun j => j.val.val,
    fun _ _ he => Subtype.ext (Subtype.ext he)⟩
  let t (z : Live h → Fin m) := times B b (fill h z)
  have hc (z : Live h → Fin m) (j : Live h) : t z (v j) = u + tick (z j) := by
    change times B b _ j.val.val = _
    rw [outside_time, fill_live]
    simp [tick,Nat.add_assoc]
  have hf (z : Live h → Fin m) : clip u (t z) = clip u (t y) := fixed_clip b h z y
  refine ⟨candidates T (past label u (clip u (t y))) v,?_,?_⟩
  · rintro z ⟨_,az⟩
    rw [← hf z]
    refine prepare az v z (hc z) ?_
    intro i S hs' x hx hl
    let a : Outside B := ⟨x,disjoint_left.mp (outside i S hs') hx⟩
    have hn : h a = none := by
      change u < times B b (fill h z) a.val at hl
      rw [outside_time] at hl
      cases ha : h a with
      | none => rfl
      | some j =>
        have he : fill h z a = Sum.inl j := by
          unfold fill
          split <;> simp_all
        rw [he] at hl
        simp [tick] at hl
        omega
    exact ⟨⟨a,hn⟩,rfl⟩
  · intro z hz
    refine ⟨(hf z).symm ▸ hy,?_⟩
    have hp (i : ι) : t z (label i) ≤ u := by
      have he := congrFun (hf z) (label i)
      have hl : t y (label i) ≤ u := ay.1 i
      unfold clip at he
      omega
    rw [← hf z] at hz
    have hprev (i : ι) (x : V) (hx : x ∈ past label u (clip u (t z)) i) :
        t z x ≤ t z (label i) := by
      have hle := (mem_filter.mp hx).2.1
      have := hp i
      unfold clip at hle
      omega
    obtain ⟨rep,hi,hr⟩ := short_completes (u := u) (t z) T _
      (fun i x hx => (hprev i x hx).trans (hp i)) v z (hc z) hz
    refine ⟨fun i => (min_le_left _ _).trans (hp i),rep,hi,fun i => ?_⟩
    obtain ⟨h₁,h₂,S,hS,hm,he,_⟩ := hr i
    change u < clip _ (t z) _ ∧ _
    refine ⟨lt_min h₁ (by omega),(min_le_left _ _).trans h₂,S,hS,hm,?_⟩
    intro x hx hn
    exact min_le_min (hprev i x (he (mem_erase.mpr ⟨hn,hx⟩))) le_rfl

def stamped {w n : ℕ} (B : Finset V) (b : B → Fin n)
    (S : Finset (Outside B)) (a : S → Fin w) (x : V) : ℕ :=
  if hx : x ∈ B then min (tick (b ⟨x,hx⟩)) (w+1)
  else if hy : (⟨x,hx⟩ : Outside B) ∈ S then tick (a ⟨_,hy⟩) else w+1

theorem stamped_eq {n : ℕ} (w : ℕ) (b : B → Fin n) (a : Outside B → Fin n) :
    stamped B b (prefixSet w a) (mark w a) = clip w (tick ∘ join B b a) := by
  funext x
  by_cases hx : x ∈ B
  · simp [stamped,clip,join,Equiv.piEquivPiSubtypeProd,hx]
  simp only [stamped,dite_eq_right hx,clip,Function.comp_apply]
  have he : join B b a x = a ⟨x,hx⟩ := by simp [join,Equiv.piEquivPiSubtypeProd,hx]
  rw [he]
  split
  · rename_i hy
    have hh := (mem_filter.mp hy).2
    exact (min_eq_left (le_trans hh (Nat.le_succ w))).symm
  · rename_i hy
    have hh : ¬ tick (a ⟨x,hx⟩) ≤ w := fun h => hy (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact (min_eq_right (by omega)).symm

/-- Complete rank experiment for a fixed pattern. The labels, early test
and tail families may be functions of all ranks on the negative row.
After comparison only ordinary independent marks remain. -/
theorem rank_to_mask {step w l n : ℕ} [NeZero w] [NeZero l]
    (hw : w = u+step) (hn : n = w+l) (small : Fintype.card ι ≤ 3)
    (B : Finset V) (T : (B → Fin n) → ι → Finset (Finset V))
    (outside : ∀ b i, ∀ S ∈ T b i, Disjoint S B)
    (label : (B → Fin n) → ι → V) (early : (B → Fin n) → (V → ℕ) → Prop) :
    E (fun r : V → Fin n =>
      let b := fun x : B => r x.val
      let t := tick ∘ r
      bit (early b (clip u t) ∧ Assigned (T b) (label b) u step t)) ≤
    4800 ^ Fintype.card ι * E (fun b : B → Fin n =>
      Prefix.avg ((w:ℝ)/(w+l)) univ (fun S : Finset (Outside B) =>
        E fun a : S → Fin w =>
          let t := stamped B b S a
          bit (early b (clip u t) ∧ Ordinary (T b) (label b) u step t))) := by
  rw [E_split (fun x => x ∈ B)]
  have scale {Ω : Type} [Fintype Ω] (F : Ω → ℝ) (c : ℝ) :
      c * E F = E (fun x => c * F x) := by unfold E; rw [← mul_div_assoc,mul_sum]
  rw [scale]
  have mono {Ω : Type} {i j : Fintype Ω} {f g : Ω → ℝ}
      (h : ∀ x, f x ≤ g x) : @E Ω i f ≤ @E Ω j g := by
    cases Subsingleton.elim i j
    exact E_mono h
  apply mono
  intro b
  have key (y : Outside B → Fin n) (x : B) : join B b y x.val = b x := by
    simp [join,Equiv.piEquivPiSubtypeProd,x.property]
  have raw : E (fun a : Outside B → Fin n =>
      let t := tick ∘ join B b a
      bit (early b (clip u t) ∧ Assigned (T b) (label b) u step t)) ≤
      4800 ^ Fintype.card ι * E (fun a : Outside B → Fin n =>
      let t := tick ∘ join B b a
      bit (early b (clip u t) ∧ Ordinary (T b) (label b) u step (clip w t))) := by
    have he : n = u+(step+l) := by omega
    clear hn
    subst n
    rw [hw]
    have : NeZero (step+l) := ⟨by have := NeZero.pos l; omega⟩
    exact conditional (Nat.le_add_right step l) small b _ (outside b) _ _
  subst n
  refine le_trans ?_ (le_trans raw ?_)
  · apply E_mono
    intro y
    have he : (fun x : B => join B b y x.val) = b := funext (key y)
    change bit (early (fun x : B => join B b y x.val) _ ∧
      Assigned (T (fun x : B => join B b y x.val)) (label (fun x : B => join B b y x.val)) _ _ _) ≤ _
    rw [he]
    exact le_rfl
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← ordinary_law]
    apply E_mono
    intro a
    dsimp only
    rw [stamped_eq]
    have he (t : V → ℕ) : clip u (clip w t) = clip u t := by
      funext x
      unfold clip
      omega
    rw [he]

end ErdosAsymptotic.Trial
