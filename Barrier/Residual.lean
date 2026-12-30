import Barrier.NormalStop
import Asymptotic.Targets
noncomputable section
namespace Barrier.Restrict
open Real Finset ErdosAsymptotic.Grid
variable {V I : Type} [DecidableEq V] [Fintype I]

/-- An index is retained even when its two signs have both died. -/
structure Board (V I : Type) where
  fresh : Finset V
  edge : I → Finset V
  live : Bool → I → Prop
  one : I → ℝ
  two : I → ℝ

namespace Board
variable (s : Board V I) (x y : V) (c : Bool) (i : I)
def bad : Prop := ∀ f : V → Bool, ∃ c i, s.live c i ∧ ∀ v ∈ s.edge i, f v = c

structure Sound (n : ℝ) : Prop where
  blocked : s.bad
  size : ∀ i, ((s.edge i).card:ℝ) ≤ n
  first : ∀ i, 0 ≤ s.one i
  second : ∀ i, 0 ≤ s.two i
  count : ∀ i, s.one i + s.two i = ((s.edge i \ s.fresh).card:ℝ)

def hit (x : V) (i : I) := x ∈ s.edge i
def mark (i j : I) := ∃ v, v ∉ s.fresh ∧ v ∈ s.edge i ∧ v ∈ s.edge j
def keep (x : V) (pair : Bool) : Board V I :=
  {s with fresh := s.fresh.erase x
          one := fun i => s.one i + if pair then 0 else bit (s.hit x i)
          two := fun i => s.two i + if pair then bit (s.hit x i) else 0}

def paint (x : V) (b : Bool) : Board V I :=
  {s with fresh := s.fresh.erase x
          edge := fun i => (s.edge i).erase x
          live := fun c i => s.live c i ∧ (s.hit x i → b = c)}

variable {s x y c i} {n : ℝ}

theorem Sound.keep (h : s.Sound n) (hx : x ∈ s.fresh) (b : Bool) :
    (s.keep x b).Sound n := by
  refine ⟨h.blocked,h.size,fun i => add_nonneg (h.first i) ?_,
    fun i => add_nonneg (h.second i) ?_,?_⟩
  · split <;> simp [bit_nn]
  · split <;> simp [bit_nn]
  intro i
  have eq : (s.keep x b).one i + (s.keep x b).two i =
      s.one i + s.two i + bit (s.hit x i) := by cases b <;> simp [Board.keep] <;> ring
  rw [eq,h.count]
  change _ = ((s.edge i \ s.fresh.erase x).card:ℝ)
  by_cases hi : s.hit x i
  · have he : s.edge i \ s.fresh.erase x = insert x (s.edge i \ s.fresh) := by
      ext v
      by_cases hv : v = x
      · subst v; simp [show x ∈ s.edge i from hi]
      simp [hv]
    rw [he,card_insert_of_notMem (by simp [hx]),bit_pos hi]
    push_cast; rfl
  have he : s.edge i \ s.fresh.erase x = s.edge i \ s.fresh := by
    ext v
    by_cases hv : v = x
    · subst v; simp [show x ∉ s.edge i from hi]
    simp [hv]
  rw [he,bit_neg hi,add_zero]

theorem Sound.paint (h : s.Sound n) (hx : x ∈ s.fresh) (b : Bool) :
    (s.paint x b).Sound n := by
  refine ⟨?_,fun i => le_trans (Nat.cast_le.mpr (card_le_card (erase_subset x _))) (h.size i),
    h.first,h.second,?_⟩
  · intro f
    obtain ⟨c,i,hl,hm⟩ := h.blocked (fun v => if v = x then b else f v)
    refine ⟨c,i,⟨hl,fun hi => by simpa using hm x hi⟩,fun v hv => ?_⟩
    obtain ⟨hne,hi⟩ := mem_erase.mp hv
    simpa [hne] using hm v hi
  intro i
  have he : (s.edge i).erase x \ s.fresh.erase x = s.edge i \ s.fresh := by
    ext v
    by_cases hv : v = x
    · subst v; simp [hx]
    simp [hv]
  change s.one i + s.two i = (((s.edge i).erase x \ s.fresh.erase x).card:ℝ)
  rw [he,h.count]

theorem mark_keep (s : Board V I) (x : V) (b : Bool) :
    (s.keep x b).mark = fun i j => s.mark i j ∨ s.hit x i ∧ s.hit x j := by
  funext i j
  apply propext
  constructor
  · rintro ⟨v,hv,hi,hj⟩
    by_cases h : v = x
    · subst v;exact Or.inr ⟨hi,hj⟩
    exact Or.inl ⟨v,fun hm => hv (mem_erase.mpr ⟨h,hm⟩),hi,hj⟩
  rintro (⟨v,hv,hi,hj⟩|⟨hi,hj⟩)
  · exact ⟨v,fun hm => hv (mem_of_mem_erase hm),hi,hj⟩
  exact ⟨x,notMem_erase _ _,hi,hj⟩

theorem mark_paint (hx : x ∈ s.fresh) (b : Bool) : (s.paint x b).mark = s.mark := by
  funext i j
  apply propext
  constructor
  · rintro ⟨v,hv,hi,hj⟩
    exact ⟨v,fun hm => hv (mem_erase.mpr ⟨(mem_erase.mp hi).1,hm⟩),
      mem_of_mem_erase hi,mem_of_mem_erase hj⟩
  rintro ⟨v,hv,hi,hj⟩
  have h : v ≠ x := by rintro rfl; contradiction
  exact ⟨v,fun hm => hv (mem_of_mem_erase hm),mem_erase.mpr ⟨h,hi⟩,mem_erase.mpr ⟨h,hj⟩⟩

end Board
end Barrier.Restrict
