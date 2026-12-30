module
public import Asymptotic.Colour
public import Asymptotic.Marks

@[expose] public section
noncomputable section
namespace ErdosAsymptotic.Colour
open Finset Trial Grid Late

variable {V : Type} [DecidableEq V] [Fintype V]
  {H : Finset (Finset V)} {B : Finset V} {L Y : Fin 3 → V} {t : V → ℕ}
  {s j step : ℕ} {I : Bool} {M : Finset (Fin 3)}

def cutoff (s j step : ℕ) (I : Bool) := if I then s else s - (j-1)*step

/-- The first tail may have one exceptional mark in either case.
This deliberate relaxation still retains the earlier cutoff in case II. -/
def Peak (H : Finset (Finset V)) (B : Finset V) (L : Fin 3 → V) (t : V → ℕ)
    (s j step : ℕ) (I : Bool) (i : Fin 3) (y : V) : Prop :=
  ∃ S ∈ tails H B (L i), y ∈ S ∧ s-j*step < t y ∧
    ∀ x ∈ S, x ≠ y → t x < t y ∧ (i = 0 → t x ≤ cutoff s j step I)

def Early (H : Finset (Finset V)) (B : Finset V) (L : Fin 3 → V)
    (s j step : ℕ) (I : Bool) (M : Finset (Fin 3)) (t : V → ℕ) : Prop :=
  (0 ∈ M → I = true ∧ t (L 0) = s) ∧
  ∃ Y : Fin 3 → V, Function.Injective Y ∧ ∀ i, i ∉ M →
    t (Y i) ≤ s+j*step ∧ Peak H B L t s j step I i (Y i)

def ShortTriple (H : Finset (Finset V)) (B : Finset V) (L : Fin 3 → V)
    (s j step : ℕ) (I : Bool) (t : V → ℕ) : Prop :=
  ∃ Y : Fin 3 → V, Function.Injective Y ∧ ∀ i,
    t (Y i) ≤ s+j*step+step ∧ Peak H B L t s j step I i (Y i)

abbrev slot (M : Finset (Fin 3)) : M ↪ Fin 3 := Function.Embedding.subtype _

theorem classify (h : Triple H B t s j step I L Y) :
    ∃ M : Finset (Fin 3), Early H B L s j step I M (clip (s+j*step) t) ∧
      Assigned (tails H B ∘ L ∘ slot M) (L ∘ slot M) (s+j*step) step t := by
  let M := univ.filter fun i => s+j*step < t (Y i)
  have hm (i : Fin 3) : i ∈ M ↔ s+j*step < t (Y i) := by simp [M]
  refine ⟨M,⟨?_,Y,h.latest,?_⟩,h.assigned (slot M) (fun i => (hm _).mp i.property)⟩
  · intro hm₀
    have hh := (hm _).mp hm₀
    obtain ⟨_,_,_,_,_,_,he⟩ := h.witness 0
    have hi : I = true := by
      cases I
      · have := he rfl rfl; omega
      · rfl
    refine ⟨hi,?_⟩
    rw [clip,h.first hi]
    omega
  · intro i hn
    have he := le_of_not_gt (mt (hm i).mpr hn)
    obtain ⟨S,hS,hy,hd,ht,hp,hb⟩ := h.witness i
    refine ⟨(min_le_left _ _).trans he,S,hS,hy,?_,?_⟩
    · unfold clip; omega
    intro x hx hne
    have ht' := ht x hx hne
    refine ⟨by unfold clip; omega,?_⟩
    rintro rfl
    apply le_trans (min_le_left _ _)
    cases hi : I with
    | true => simpa [cutoff,h.first hi] using hp x hx hne
    | false => exact ht'.le.trans (hb rfl hi)

omit [Fintype V] in
theorem merge_patterns (he : Early H B L s j step I M (clip (s+j*step) t))
    (hl : Ordinary (tails H B ∘ L ∘ slot M) (L ∘ slot M) (s+j*step) step t) :
    ShortTriple H B L s j step I t := by
  obtain ⟨h₀,Y,hY,hE⟩ := he
  obtain ⟨hp,Z,hZ,hL⟩ := hl
  let f := fun i => if h : i ∈ M then Z ⟨i,h⟩ else Y i
  have early (i : Fin 3) (hn : i ∉ M) : t (Y i) ≤ s+j*step := by
    have hh := (hE i hn).1
    unfold clip at hh
    omega
  have late (i : M) := (hL i).1
  refine ⟨f,?_,?_⟩
  · intro a b hab
    unfold f at hab
    split at hab <;> split at hab
    · exact congrArg Subtype.val (hZ hab)
    · rename_i ha hb
      exact ((late ⟨a,ha⟩).not_ge (hab.symm ▸ early b hb)).elim
    · rename_i ha hb
      exact ((late ⟨b,hb⟩).not_ge (hab ▸ early a ha)).elim
    · exact hY hab
  · intro i
    unfold f
    split
    · rename_i hi
      let a : M := ⟨i,hi⟩
      obtain ⟨hd,hw,S,hS,hy,ht⟩ := hL a
      have hu : t (L i) ≤ s+j*step := hp a
      refine ⟨hw,S,hS,hy,by change _ < t (Z a); omega,?_⟩
      intro x hx hne
      have hle : t x ≤ t (L i) := ht x hx hne
      refine ⟨lt_of_le_of_lt (hle.trans hu) hd,?_⟩
      intro hi₀
      obtain ⟨hI,hs⟩ := h₀ (hi₀ ▸ hi)
      rw [hi₀] at hu hle
      unfold clip at hs
      rw [cutoff,hI,ite_eq_left rfl]
      omega
    · rename_i hi
      have hy := early i hi
      obtain ⟨_,S,hS,hm,hd,ht⟩ := hE i hi
      refine ⟨by omega,S,hS,hm,lt_of_lt_of_le hd (min_le_left _ _),?_⟩
      intro x hx hne
      obtain ⟨hlt,hc⟩ := ht x hx hne
      unfold clip at hlt hc
      exact ⟨by omega,fun hi₀ => by have := hc hi₀; omega⟩

/-- The optimizer event for three specified slots, including any test
of the negative row, is charged to an ordinary marked triple. -/
theorem triple_to_mask {w l n : ℕ} [NeZero w] [NeZero l]
    (hw : w = s+j*step+step) (hn : n = w+l)
    (H : Finset (Finset V)) (B : Finset V) (I : Bool)
    (L : Fin 3 → V) (test : (B → Fin n) → Prop) :
    E (fun r : V → Fin n => bit (test (fun x => r x.val) ∧
      ∃ Y, Triple H B (tick ∘ r) s j step I L Y)) ≤
    (8 * 4800^3) * E (fun b : B → Fin n =>
      Prefix.avg ((w:ℝ)/(w+l)) univ (fun S : Finset (Outside B) =>
        E fun a : S → Fin w => bit (test b ∧
          ShortTriple H B L s j step I (stamped B b S a)))) := by
  let A (M : Finset (Fin 3)) (r : V → Fin n) :=
    (test (fun x => r x.val) ∧ Early H B L s j step I M (clip (s+j*step) (tick ∘ r))) ∧
    Assigned (tails H B ∘ L ∘ slot M) (L ∘ slot M) (s+j*step) step (tick ∘ r)
  let Z := E (fun b : B → Fin n =>
    Prefix.avg ((w:ℝ)/(w+l)) univ (fun S : Finset (Outside B) =>
      E fun a : S → Fin w => bit (test b ∧ ShortTriple H B L s j step I (stamped B b S a))))
  have hw' := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos w)
  have hl' := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos l)
  have hp : 0 ≤ (w:ℝ)/(w+l) := by positivity
  have hp' : (w:ℝ)/(w+l) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hz : 0 ≤ Z := by
    apply E_nn
    intro b
    exact (Prefix.avg_const _ _ 0).symm.trans_le
      (Prefix.avg_mono hp hp' fun _ _ => E_nn fun _ => bit_nn _)
  have bound (M : Finset (Fin 3)) :
      E (fun r => bit (A M r)) ≤ 4800^3 * Z := by
    have small : Fintype.card M ≤ 3 := by
      rw [Fintype.card_coe]; simpa using card_le_univ M
    refine (rank_to_mask (u := s+j*step) (step := step) hw hn small B
      (fun _ => tails H B ∘ L ∘ slot M) (fun _ _ _ h => tails_disjoint h)
      (fun _ => L ∘ slot M) (fun b t => test b ∧ Early H B L s j step I M t)).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4800) small) hz)
    refine mul_le_mul_of_nonneg_left (E_mono fun b => ?_) (by positivity)
    refine Prefix.avg_mono hp hp' fun S _ => E_mono fun a => bit_le ?_
    rintro ⟨⟨hb,h⟩,ht⟩
    exact ⟨hb,merge_patterns h ht⟩
  refine le_trans (union_bound (I := univ) (Q := A) ?_) ?_
  · rintro r ⟨ht,Y,h⟩
    obtain ⟨M,he,ha⟩ := classify h
    exact ⟨M,mem_univ _,⟨ht,he⟩,ha⟩
  · refine (sum_le_sum fun M _ => bound M).trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul]
    change _ = _ * Z
    norm_num
    ring

end ErdosAsymptotic.Colour
