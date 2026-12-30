import Barrier.LinkClock

noncomputable section
namespace Barrier.Arena
open Finset ErdosAsymptotic.Exchange ErdosAsymptotic.Colour
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

open Rows
variable {D : ℕ} [NeZero D] (M : System V (Fin D) I)

def restrictTo (P : I → Prop) : System V (Fin D) I := by
  classical exact { M with rows := M.rows.filter P }

open scoped Classical
theorem in_restrict {P : I → Prop} {i : I} : i ∈ (restrictTo M P).rows ↔ i ∈ M.rows ∧ P i :=
  mem_filter

theorem fee_void (F : Finset V) (u w : ℕ) (x : V → Fin D) (a : V)
    (h : ∀ i ∈ M.rows, ¬ contact M F a i) :
    fee M F u w x a = 0 := by
  have hr : ¬tailReady M F u a x := fun ⟨i,hi,hc,_⟩ => h i hi hc
  have ha : available M F u x a = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨_,_,i,hi,hc,_⟩ := (mem_filter.mp hz).2
    exact h i hi hc
  simp [fee,hr,ha]

def RichAt (F : Finset V) (r : V → ℕ) (α n : ℝ) (s j g : ℕ) (x : V → Fin D) :=
  minAt M F s x ∧ (∑ v ∈ F \ M.fresh,(r v:ℝ)) ≤ 4*(4*α)*n ∧
    8*(4*α)*n ≤ Opportunity M F r (s+j*g) g x

variable {M} {A : Arena V I} {c : Bool} {b : I} {s j : ℕ} {x : V → Fin D}
theorem split_witness (hw : A.Wins c b s j)
    (he : M.edge = A.edge) (ht : stamp M x = A.time c) (hr : M.rows = A.rows c)
    (hmin : minAt M (A.edge b) s x)
    (P : I → Prop) (L : I → Prop) (C : Prop)
    (hf : ∀ v ∈ M.fresh, ∀ i ∈ M.rows, P i → contact M (A.edge b) v i → L i ∧ C)
    (r : V → ℕ) {α n : ℝ} (ha : 0 < α) (hn : 0 < n) :
    let F := A.edge b
    let d := s-j*A.step
    let u := s+j*A.step
    let U := restrictTo M P
    let W := restrictTo M (fun i => ¬P i)
    Preset M F s j A.step x ∧
    (Packed W F d u A.step 3 x ∨
      (Packed U F d u A.step 4 x ∧
        ((4*(4*α)*n < ∑ v ∈ F \ M.fresh,(r v:ℝ)) ∨
         Opportunity U F r u A.step x ≤ 48*α*n ∨
         (C ∧ RichAt (restrictTo M L) F r α n s j A.step x)))) := by
  let N := restrictTo M L
  let U := restrictTo M P
  let T := restrictTo M (fun _ => False)
  refine ⟨preset hw.1 he ht hr.symm.subset,?_⟩
  rcases hw.2 P with h|h
  case inr =>
    exact Or.inl (packed h he ht fun i hi hp => (in_restrict M).mpr ⟨hr.symm ▸ hi,hp⟩)
  refine Or.inr ⟨packed h he ht (fun i hi hp => (in_restrict M).mpr ⟨hr.symm ▸ hi,hp⟩),?_⟩
  by_cases large : 4*(4*α)*n < ∑ v ∈ A.edge b \ M.fresh,(r v:ℝ)
  · exact Or.inl large
  right
  by_cases low : Opportunity U (A.edge b) r (s+j*A.step) A.step x ≤ 48*α*n
  · exact Or.inl low
  have hc (v) (hv : v ∈ M.fresh) (i) (hi : i ∈ U.rows)
      (h' : contact U (A.edge b) v i) : L i ∧ C := by
    have hmem := (in_restrict M).mp hi
    exact hf v hv i hmem.1 hmem.2 h'
  have hN : 8*(4*α)*n ≤ Opportunity N (A.edge b) r (s+j*A.step) A.step x := by
    have hle := fresh_cover U (A.edge b) N rfl rfl (fun v hv i hi h' =>
      (in_restrict M).mpr ⟨((in_restrict M).mp hi).1,(hc v hv i hi h').1⟩) r
        (s+j*A.step) A.step x
    change _ ≤ _ + ∑ v ∈ A.edge b \ M.fresh, (r v:ℝ) at hle
    linarith
  refine Or.inr ⟨?_,hmin,le_of_not_gt large,hN⟩
  by_contra hno
  have hle := fresh_cover U (A.edge b) T rfl rfl (fun v hv i hi h' =>
    (hno (hc v hv i hi h').2).elim) r (s+j*A.step) A.step x
  have hz : Opportunity T (A.edge b) r (s+j*A.step) A.step x = 0 := by
    refine sum_eq_zero fun a _ => mul_eq_zero_of_right _ (fee_void T _ _ _ _ _ ?_)
    intro i hi
    exact ((in_restrict M).mp hi).2.elim
  rw [hz] at hle
  change _ ≤ 0 + ∑ v ∈ A.edge b \ M.fresh, (r v:ℝ) at hle
  linarith only [hle,large,low,mul_pos ha hn]

end Barrier.Arena
