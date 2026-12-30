import Barrier.Pressure

noncomputable section
namespace Barrier.ShortCut
open Finset ErdosAsymptotic.Grid Real Plant
open scoped Classical
variable {V I C : Type} [DecidableEq V] [Fintype V] [Fintype C]

open Rows
variable {D L t s : ℕ} [NeZero D] (M : System V (Fin D) I) (F : Finset V) {a n : ℝ}

def crowd (t : ℕ) (a n : ℝ) (x : V → Fin D) :=
  4*a*n ≤ count (Rows.labels M F) (tailReady M F t) x

def above (s : ℕ) (x : V → Fin D) := ∀ v ∈ F, s < M.time v (x v)

def realized (t : ℕ) (a n : ℝ) (x : V → Fin D) :=
  Contacts M.rows M.edge (mask M.time t x) (F ∩ M.fresh) a n

theorem inside_realized (x : V → Fin D)
    (h : Realized (Rows.labels M F) (tailReady M F t) (fun v y => arrived M t y v)
      (fun _ => False) (4*a) n x) : realized M F t a n x := by
  let f v := tailReady M F t v x ∧ arrived M t x v
  let B := (Rows.labels M F).filter f
  have hb : a*n ≤ B.card := by
    have hh := h.1
    rw [show 4*a*n/4 = a*n by ring] at hh
    refine hh.trans_eq (Eq.trans ?_ (show (∑ _ ∈ B,(1:ℝ)) = (B.card:ℝ) by simp))
    unfold B
    rw [sum_filter]
    refine sum_congr rfl fun v _ => ?_
    change bit (f v) = _
    split
    · exact bit_pos (by assumption)
    exact bit_neg (by assumption)
  refine ⟨B,hb,?_⟩
  intro v hv
  obtain ⟨h₁,⟨i,hi,hc,hr⟩,hv'⟩ := mem_filter.mp hv
  refine ⟨i,?_,?_⟩
  · rw [real_rows]
    refine (in_list _ _ _ _).mpr ⟨hi,?_⟩
    intro u hu
    by_cases hf : u ∈ F
    · have eu : u = v := mem_singleton.mp (hc ▸ mem_inter.mpr ⟨hu,hf⟩ : u ∈ ({v} : Finset V))
      exact eu.symm ▸ hv'
    exact hr u hu hf
  unfold contact at hc
  rw [← inter_assoc,hc]
  exact inter_eq_left.mpr (singleton_subset_iff.mpr (mem_inter.mp h₁).2)

theorem redraw_price {b r : V → ℕ} (h : Window M b r 0 L) (ht : t ≤ L)
    (hn : 0 < n) (ha : 0 < a) (hf : (F.card:ℝ) ≤ n) :
    a/3 * pr (crowd M F t a n) ≤ pr (realized M F t a n) := by
  have hall (v) (_ : v ∈ Rows.labels M F) : 1/3 ≤ pr (fun x => arrived M t x v) := by
    unfold arrived
    rw [one_pr v (fun u => M.time v u ≤ t)]
    exact (h.margin (Nat.zero_le _) ht v).1
  have hh := redraw (fun u => u ∉ F) (Rows.labels M F) (tailReady M F t)
    (fun v x => arrived M t x v) (fun _ => False) hn
    ((Nat.cast_le.mpr (card_le_card inter_subset_left)).trans hf)
    (by positivity : 0 < 4*a) (fun v _ => tail_reads M F t v) (fun _ _ _ => Iff.rfl)
    (fun v hv x y he => by dsimp only [arrived];rw [he v (not_not.mpr (mem_inter.mp hv).1)]) hall
  simp only [not_false_eq_true,and_true,show 4*a/12 = a/3 by ring] at hh
  exact hh.trans (pr_mono (inside_realized M F))

theorem separate_crowd :
    pr (fun x => crowd M F t a n x ∧ above M F s x) =
      pr (crowd M F t a n) * pr (above M F s) := by
  refine separate (S:=fun v => v ∉ F) ?_ ?_
  · intro x y h
    have he : count (Rows.labels M F) (tailReady M F t) x =
        count (Rows.labels M F) (tailReady M F t) y :=
      sum_congr rfl fun v _ => congrArg bit (propext (tail_reads M F t v x y h))
    unfold crowd;rw [he]
  intro x y h
  unfold above
  exact forall_congr' fun v => forall_congr' fun hv => by rw [h v (not_not.mpr hv)]

end Barrier.ShortCut
