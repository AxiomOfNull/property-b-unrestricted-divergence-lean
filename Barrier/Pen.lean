import Barrier.ThreeTests

noncomputable section
namespace Barrier.Deep
open Rows Factory Finset ErdosAsymptotic.Grid Real Restrict ShortCut
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] {D w t u L : ℕ} [NeZero D]
    (M : System V (Fin D) I) (F : Finset V)
    {b r : V → ℕ} {f : V → ℝ}

def pen (w t : ℕ) (x : V → Fin D) :=
  filled M F t x ∧ ∃ y : V, ∀ z ∈ F, z ≠ y → arrived M w x z

def stripP (v : V) (w t : ℕ) (x : V → Fin D) := w < M.time v (x v) ∧ arrived M t x v

theorem pen_price (h : Window M b r 0 L) (hw : w ≤ L)
    (hp : ∀ v ∈ F, pr (stripP M v w t) ≤ f v) :
    pr (pen M F w t) ≤ (1+3*∑ v ∈ F, f v)*pr (filled M F w) := by
  let Q v x := stripP M v w t x ∧ filled M (F.erase v) w x
  have hb (v) (hv : v ∈ F) :
      pr (Q v) ≤ (3*f v) * pr (filled M F w) := by
    have h₁ : Reads (fun u => u = v) (stripP M v w t) := by
      intro x y he
      simp only [stripP,arrived,he v rfl]
    have h₂ : Reads (fun u => ¬u = v) (filled M (F.erase v) w) := by
      intro x y he
      exact forall_congr' fun u => forall_congr' fun hu => by
        unfold arrived;rw [he u (mem_erase.mp hu).1]
    have he : pr (filled M F w) = pr (fun z => M.time v z ≤ w) * pr (filled M (F.erase v) w) := by
      unfold filled arrived
      rw [all_pr F (fun i z => M.time i z ≤ w),all_pr (F.erase v) (fun i z => M.time i z ≤ w)]
      exact (mul_prod_erase F _ hv).symm
    unfold Q
    rw [separate h₁ h₂,he,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pr_nn _)
    refine (hp v hv).trans ?_
    have hh := mul_le_mul_of_nonneg_left (h.margin (Nat.zero_le _) hw v).1 ((pr_nn _).trans (hp v hv))
    linarith only [hh]
  refine (Arena.union_two (filled M F w) (fun x => ∃ v ∈ F, Q v x) ?_).trans ?_
  · rintro x ⟨hf,y,hy⟩
    by_cases hh : filled M F w x
    · exact Or.inl hh
    unfold filled at hh
    push Not at hh
    obtain ⟨v,hv,hv'⟩ := hh
    have he : v = y := by_contra fun h => hv' (hy v hv h)
    subst y
    exact Or.inr ⟨v,hv,⟨lt_of_not_ge hv',hf v hv⟩,fun z hz =>
      hy z (mem_erase.mp hz).2 (mem_erase.mp hz).1⟩
  rw [add_mul,one_mul,mul_sum,sum_mul]
  exact add_le_add le_rfl ((union_bound (I:=F) (Q:=Q) (fun _ h => h)).trans (sum_le_sum hb))

end Barrier.Deep
