import Barrier.Normalize
noncomputable section
namespace Barrier.Array
open ErdosAsymptotic.Grid Finset

variable {V X : Type}
noncomputable def extend : (s : ℕ) → Tuple V s → Tuple (Option V) s
  | 0, _ => ()
  | s+1, (w,v) => (extend s w,some v)

theorem extend_inj (s) : Function.Injective (@extend V s) := by
  induction s with
  | zero => exact fun _ _ _ => Subsingleton.elim (α := Unit) _ _
  | succ s ih =>
    rintro ⟨w,v⟩ ⟨t,u⟩ he
    have h := Prod.mk.inj (show (extend s w,some v) = (extend s t,some u) from he)
    rw [ih h.1,Option.some.inj h.2]

theorem unpack_extend (s) (w : Tuple V s) :
    unpack s (extend s w) = (unpack s w).map some := by
  induction s with
  | zero => rfl
  | succ s ih => obtain ⟨w,v⟩ := w; simp [extend,unpack,ih]

theorem absent (s) (w : Tuple (Option V) s) (h : w ∉ Set.range (@extend V s)) :
    none ∈ unpack s w := by
  induction s with
  | zero =>
    cases w
    exact False.elim (h ⟨(),rfl⟩)
  | succ s ih =>
    obtain ⟨t,_ | v⟩ := w
    · exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ (ih t ?_)
      rintro ⟨u,rfl⟩
      exact h ⟨(u,v),rfl⟩

variable [DecidableEq V]
def padded (E : X → Finset V) (x : X) := (E x).image some

theorem pad_common (E : X → Finset V) : common (padded E) = common E := by
  funext z
  simp only [common,padded,← image_inter _ _ (Option.some_injective V),
    card_image_of_injective _ (Option.some_injective V)]

variable [Fintype X] [Fintype V] (μ : Law X) (E : X → Finset V)
theorem pad_tail (n L : ℝ) (s : ℕ) :
    tailSq μ E (fun _ => True) n s L = tailSq μ (padded E) (fun _ => True) n s L := by
  unfold tailSq
  refine Fintype.sum_of_injective _ (extend_inj _) _ _ ?_ ?_
  · intro w hw
    have h (x) : occurs (padded E) s w x = 0 := bit_neg fun h =>
      (show none ∉ padded E x by simp [padded]) (h _ (absent s w hw))
    have he : inclusion μ (padded E) s w = 0 := by
      unfold inclusion
      rw [show occurs (padded E) s w = _ from funext h,Law.const]
    simp [he]
  · intro w
    have h : occurs (padded E) s (extend s w) = occurs E s w := by
      funext x
      simp [occurs,unpack_extend,padded]
    have hv : valid (fun _ => True) s (extend s w) ↔ valid (fun _ => True) s w := by
      simp [valid,unpack_extend,List.nodup_map_iff (Option.some_injective V)]
    simp only [hv,inclusion,h]

end Barrier.Array
