import Barrier.Pen

noncomputable section
namespace Barrier.Deep
open Rows Factory Finset ErdosAsymptotic.Grid Real Restrict ShortCut
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] {D w t u L : ℕ} [NeZero D]
    (M : System V (Fin D) I) (F : Finset V)
    {b r : V → ℕ} {f : V → ℝ}

def cover (G : Finset V) (v : V) (u w t : ℕ) (x : V → Fin D) :=
  stripP M v u t x ∧ pen M F w t x ∧ above M (G \ F) t x

theorem pen_reads (P : V → Prop) (hf : ∀ v ∈ F, P v) : Reads P (pen M F w t) := by
  intro x y he
  have hh (s v) (hv : v ∈ F) : arrived M s x v ↔ arrived M s y v := by
    unfold arrived;rw [he v (hf v hv)]
  unfold pen filled
  exact and_congr (forall_congr' fun v => forall_congr' (hh t v))
    (exists_congr fun z => forall_congr' fun v => forall_congr' fun hv =>
      forall_congr' fun _ => hh w v hv)

theorem cover_cost (h : Window M b r 0 L) (hw : w ≤ L) (G : Finset V)
    {v : V} (hv : v ∈ F) (hp : ∀ i ∈ F, pr (stripP M i w t) ≤ f i)
    (hf : ∀ i, 0 ≤ f i) :
    pr (cover M F G v u w t) ≤
      3*pr (stripP M v u t)*(1+3*∑ i ∈ F, f i) *
      (pr (filled M F w)*pr (above M (G \ F) t)) := by
  let Y x := stripP M v u t x ∧ pen M (F.erase v) w t x
  have he : Reads (fun z => z ∈ F) Y := by
    refine Reads.and ?_ (pen_reads M _ _ fun _ h => (mem_erase.mp h).2)
    intro x y he;simp only [stripP,arrived,he v hv]
  have hg : Reads (fun z => ¬z ∈ F) (above M (G \ F) t) := by
    intro x y he
    unfold above
    exact forall_congr' fun z => forall_congr' fun hz => by rw [he z (mem_sdiff.mp hz).2]
  have h₀ : Reads (fun z => z = v) (stripP M v u t) := by
    intro x y he;simp only [stripP,arrived,he v rfl]
  have h₁ := pen_reads M (F.erase v) (w:=w) (t:=t) (fun z => ¬z = v)
    (fun z hz => (mem_erase.mp hz).1)
  refine le_trans (pr_mono (B:=fun x => Y x ∧ above M (G \ F) t x) ?_) ?_
  · rintro x ⟨h₁,⟨h₂,z,hz⟩,h₃⟩
    exact ⟨⟨h₁,fun i hi => h₂ i (mem_erase.mp hi).2,z,fun i hi => hz i (mem_erase.mp hi).2⟩,h₃⟩
  rw [separate he hg,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pr_nn _)
  unfold Y
  rw [separate h₀ h₁]
  have hh := pen_price M (F.erase v) h hw (t:=t)
    (fun i hi => hp i (mem_erase.mp hi).2)
  have hz : pr (filled M (F.erase v) w) ≤ 3*pr (filled M F w) := by
    have he : pr (filled M F w) = pr (fun z => M.time v z ≤ w) * pr (filled M (F.erase v) w) := by
      unfold filled arrived
      rw [all_pr F (fun i z => M.time i z ≤ w),all_pr (F.erase v) (fun i z => M.time i z ≤ w)]
      exact (mul_prod_erase F _ hv).symm
    rw [he]
    linarith only [mul_le_mul_of_nonneg_right (h.margin (Nat.zero_le _) hw v).1
      (pr_nn (filled M (F.erase v) w))]
  have hn : ∑ i ∈ F.erase v, f i ≤ ∑ i ∈ F, f i :=
    sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => hf _
  refine le_trans (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn (by norm_num))) hz (pr_nn _)
    (by have := sum_nonneg (s:=F) (fun i _ => hf i);positivity))) (pr_nn _)) ?_
  exact le_of_eq (by ring)

end Barrier.Deep
