import Barrier.GridTheorem
import Barrier.TwoPoints
import Barrier.Simultaneous

noncomputable section
namespace Barrier.Rows
open Finset ErdosAsymptotic.Grid Plant Real

variable {V R C : Type} [Fintype V] [DecidableEq V] [Fintype C] {D L : ℕ} [NeZero D]
    (M : System V (Fin D) R) (r : V → ℕ) (F : C → Finset V)
    (μ : Law C) (w : R → ℝ) (q : ℕ → ℝ)

def projection (i : R) := M.edge i ∩ M.fresh
def centers (c : C) := F c ∩ M.fresh
def overlap (c : C) (i : R) := ∃ v ∈ M.edge i ∩ F c, v ∉ M.fresh
def frame (L : ℕ) (α n : ℝ) : Frame V R (Fin L × (V → Fin D)) C where
  T := M.rows
  A := M.edge
  r v := (r v:ℝ)
  s := base M.time
  ρ := density q
  w := w
  μ := μ
  F := centers M F
  P y c := good M (4*α) n (F c) (y.1.val+1) y.2

theorem real_rows (t : ℕ) (x : V → Fin D) :
    ready M.rows M.edge (mask M.time t x) = activeList M t x := by
  classical
  ext i
  rw [in_list]
  simp [ready,mask,contained,arrived,subset_iff]

theorem realize (α n : ℝ) (t : ℕ) (x : V → Fin D) (c : C)
    (h : good M (4*α) n (F c) t x) :
    Contacts M.rows M.edge (mask M.time t x) (centers M F c) α n := by
  classical
  let B := (labels M (F c)).filter fun v => singletonAt M (F c) t v x
  have hc : count (labels M (F c)) (singletonAt M (F c) t) x = (B.card:ℝ) := by
    simp [B,count,bit]
  have hb := h.1
  rw [hc] at hb
  refine ⟨B,by linarith,?_⟩
  intro v hv
  obtain ⟨h₁,i,hi,he⟩ := mem_filter.mp hv
  refine ⟨i,by rw [real_rows];exact hi,?_⟩
  unfold contact at he
  rw [centers,← inter_assoc,he]
  exact inter_eq_left.mpr (singleton_subset_iff.mpr (mem_inter.mp h₁).2)

theorem few_misses (t : ℕ) (x : V → Fin D) (c : C) {d : ℝ}
    (h : ((misses M (F c) t x).card:ℝ) ≤ d) :
    ∑ i ∈ ready M.rows M.edge (mask M.time t x),
      Product.missed (projection M) (centers M F c) i ≤
      d + ∑ i ∈ ready M.rows M.edge (mask M.time t x), bit (overlap M F c i) := by
  classical
  rw [real_rows]
  refine le_trans ?_ (add_le_add_left h _)
  have he : ((misses M (F c) t x).card:ℝ) =
      ∑ i ∈ activeList M t x, bit (Disjoint (M.edge i) (F c)) := by
    rw [← mul_one ((misses M (F c) t x).card:ℝ),← nsmul_eq_mul,← sum_const,misses,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : Disjoint (M.edge i) (F c) <;> simp [hi,bit]
  rw [he,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold Product.missed
  by_cases hh : Disjoint (centers M F c) (projection M i)
  · rw [bit_pos hh]
    by_cases hd : Disjoint (M.edge i) (F c)
    · rw [bit_pos hd];exact le_add_of_nonneg_right (bit_nn _)
    obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp hd
    have ho : overlap M F c i := ⟨v,mem_inter.mpr ⟨hv,hv'⟩,fun hf =>
      disjoint_left.mp hh (mem_inter.mpr ⟨hv',hf⟩) (mem_inter.mpr ⟨hv,hf⟩)⟩
    rw [bit_pos ho]; exact le_add_of_nonneg_left (bit_nn _)
  rw [bit_neg hh]; exact add_nonneg (bit_nn _) (bit_nn _)

end Barrier.Rows
