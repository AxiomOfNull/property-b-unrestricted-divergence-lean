import Barrier.Box
import Barrier.CommonGrid

/-! Concrete indexed residual rows. All contact and miss counts refer to the
same list selected by containment. Points with different speeds can have
different maps from uniform seeds to integer ranks. -/
noncomputable section
namespace Barrier
namespace Rows
open Finset ErdosAsymptotic.Grid
variable {V U R : Type*} [DecidableEq V]

structure System (V U R : Type*) where
  rows : Finset R
  edge : R → Finset V
  time : V → U → ℕ
  fresh : Finset V
  last : ℕ
  limit : ℕ

variable (M : System V U R)

def reveal (i : ℕ) (v : V) (u : U) := min (M.time v u) (i+1)
theorem nested : Nested (obs (reveal M)) := by
  intro i j hij x y h
  funext v
  have he := congrArg (fun t => min t (i+1)) (congrFun h v)
  simp only [obs,reveal,min_assoc,min_eq_right (Nat.add_le_add_right hij 1)] at he
  exact he

def arrived (t : ℕ) (x : V → U) (v : V) := M.time v (x v) ≤ t
def contained (t : ℕ) (x : V → U) (e : R) :=
  ∀ v ∈ M.edge e, arrived M t x v
def activeList (t : ℕ) (x : V → U) : Finset R := by
  classical exact M.rows.filter (contained M t x)

theorem in_list (t : ℕ) (x : V → U) (e : R) :
    e ∈ activeList M t x ↔ e ∈ M.rows ∧ contained M t x e := by
  classical exact mem_filter

def misses (F : Finset V) (t : ℕ) (x : V → U) :=
  (activeList M t x).filter fun e => Disjoint (M.edge e) F

def bad (x : V → U) := M.limit < (activeList M M.last x).card

def labels (F : Finset V) := F ∩ M.fresh
def contact (F : Finset V) (v : V) (e : R) := M.edge e ∩ F = {v}

def tailReady (F : Finset V) (t : ℕ) (v : V) (x : V → U) :=
  ∃ e ∈ M.rows, contact M F v e ∧ ∀ u ∈ M.edge e, u ∉ F → arrived M t x u

def singletonAt (F : Finset V) (t : ℕ) (v : V) (x : V → U) :=
  ∃ e ∈ activeList M t x, contact M F v e

def minAt (F : Finset V) (s : ℕ) (x : V → U) :=
  (∀ v ∈ F, s ≤ M.time v (x v)) ∧ ∃ v ∈ F, M.time v (x v) = s

def many (F : Finset V) (x : V → U) := M.limit < (misses M F M.last x).card

def good (a n : ℝ) (F : Finset V) (t : ℕ) (x : V → U) :=
  a*n/4 ≤ count (labels M F) (singletonAt M F t) x ∧ (misses M F t x).card ≤ M.limit

def trial (F : Finset V) (s i w : ℕ) : Test V U V where
  S v := v ∉ F
  step := i
  minimum := minAt M F s
  labels := labels M F
  ready := tailReady M F w
  inside v x := arrived M w x v
  excess := many M F

theorem min_reads (F : Finset V) (s : ℕ) :
    Reads (fun v => ¬ (v ∉ F)) (minAt M F s) := by
  intro x y he
  have hh v (hv : v ∈ F) := he v (not_not.mpr hv)
  unfold minAt
  exact and_congr (forall_congr' fun v => forall_congr' fun hv => by rw [hh v hv])
    (exists_congr fun v => and_congr_right fun hv => by rw [hh v hv])

theorem tail_reads (F : Finset V) (w : ℕ) (v : V) :
    Reads (fun u => u ∉ F) (tailReady M F w v) := by
  intro x y h
  unfold tailReady
  refine exists_congr fun e => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine forall_congr' fun u => forall_congr' fun _ => forall_congr' fun hu => ?_
  unfold arrived
  rw [h u hu]

theorem many_reads (F : Finset V) : Reads (fun v => v ∉ F) (many M F) := by
  intro x y h
  have eq : misses M F M.last x = misses M F M.last y := by
    ext e
    simp only [misses,mem_filter,in_list]
    by_cases hd : Disjoint (M.edge e) F
    · refine and_congr (and_congr Iff.rfl ?_) Iff.rfl
      refine forall_congr' fun u => forall_congr' fun hu => ?_
      unfold arrived
      rw [h u (disjoint_left.mp hd hu)]
    · simp [hd]
  unfold many
  rw [eq]

theorem many_bad (F : Finset V) (x) (h : many M F x) : bad M x :=
  h.trans_le (card_le_card (filter_subset _ _))

theorem persist (F : Finset V) {s i w t : ℕ} {a n : ℝ}
    (hw : w ≤ t) (ht : t ≤ M.last) (x : V → U)
    (h : (trial M F s i w).success a n x) : good M a n F t x := by
  constructor
  · refine h.1.trans (count_mono (labels M F) (A := fun v y =>
       tailReady M F w v y ∧ arrived M w y v) x ?_)
    rintro v _ ⟨⟨e,he,hc,hr⟩,hv⟩
    refine ⟨e,(in_list _ _ _ _).mpr ⟨he,?_⟩,hc⟩
    intro u hu
    by_cases hf : u ∈ F
    · have eu : u = v := mem_singleton.mp (hc ▸ mem_inter.mpr ⟨hu,hf⟩ :
        u ∈ ({v} : Finset V))
      subst u
      exact hv.trans hw
    · exact (hr u hu hf).trans hw
  · refine le_trans (card_le_card ?_) (le_of_not_gt (show ¬ many M F x from h.2))
    intro e he
    simp only [misses,mem_filter,in_list] at he ⊢
    exact ⟨⟨he.1.1,fun v hv => (he.1.2 v hv).trans ht⟩,he.2⟩

variable [Fintype V] [Fintype U] [Nonempty U]

theorem valid (F : Finset V) (s i w : ℕ) {n : ℝ} (hf : (F.card : ℝ) ≤ n)
    (hp : ∀ v ∈ labels M F, 1/3 ≤ pr (fun x => arrived M w x v)) :
    (trial M F s i w).Valid (bad M) n := by
  refine ⟨(Nat.cast_le.mpr (card_le_card inter_subset_left)).trans hf,
    min_reads _ _ _,fun v _ => tail_reads M F w v,?_,hp,many_reads _ _,many_bad _ _⟩
  intro v hv x y h
  have eq : x v = y v := h v (not_not.mpr (mem_inter.mp hv).1)
  change arrived M w x v ↔ arrived M w y v
  unfold arrived
  rw [eq]

end Rows
end Barrier
