import Barrier.Toll

noncomputable section
namespace Barrier.ShortCut
open Finset ErdosAsymptotic.Grid Real Plant
open scoped Classical
variable {V I C : Type} [DecidableEq V] [Fintype V] [Fintype C]

open Rows
variable {D L t s : ℕ} [NeZero D] (M : System V (Fin D) I) {a n : ℝ}

variable (r : V → ℕ) (F : Finset V) {d L₀ : ℝ}


def incident (Z : Finset V) (s t : ℕ) (d n : ℝ) (x : V → Fin D) :=
  Z ⊆ F ∧ above M F s x ∧ (d*n ≤ velocity r Z ∨ double M F Z s t x)

theorem reads_incident (Z : Finset V) :
    Reads (fun v => ¬ v ∉ F) (incident M r F Z s t d n) := by
  have hh (x y : V → Fin D) (h : ∀ v, ¬v ∉ F → x v = y v) :
      incident M r F Z s t d n x → incident M r F Z s t d n y := by
    rintro ⟨hz,hx,hq⟩
    have he (v) (hv : v ∈ F) : x v = y v := h v (not_not.mpr hv)
    have hy : above M F s y := fun v hv => by rw [← he v hv];exact hx v hv
    refine ⟨hz,hy,?_⟩
    rcases hq with hh|⟨_,v,hv,u,hu,hv',hu'⟩
    · exact Or.inl hh
    exact Or.inr ⟨hy,v,hv,u,hu,by unfold arrived;rw [← he v (hz hv)];exact hv',
      by unfold arrived;rw [← he u (hz (mem_erase.mp hu).2)];exact hu'⟩
  exact fun x y h => ⟨hh x y h,hh y x (fun v hv => (h v hv).symm)⟩

theorem warning_bound (hn : 0 < n) (ha : 0 < a) (hd : 20*a < d) (hl : 0 ≤ L₀)
    (hf : ∀ v ∈ M.fresh, r v = 1) (hu : velocity r F ≤ 2*n)
    (hp : ∀ v ∈ F, probAt (gate M F s) v (fun x => M.time v x ≤ t) ≤ L₀/n*(r v:ℝ)) :
    pr (fun x => warning M r F s t d n x ∧ ¬ crowd M F t a n x) ≤
      toll a L₀ d (excess M r F n a) / n * pr (above M F s) *
        E (fun x => velocity r (tails M F t x)) := by
  let P := excess M r F n a
  let Q (Z : Finset V) x := (¬ P → velocity r Z ≤ 20*a*n) ∧ incident M r F Z s t d n x
  rw [← exp_mul]
  refine charge_key (fun v => v ∉ F) (tails M F t) _ Q
    (fun Z => toll a L₀ d P / n * pr (above M F s) * velocity r Z) ?_ ?_ ?_ ?_
  · intro x y he
    ext v
    simp only [tails,mem_filter,tail_reads M F t v x y he]
  · intro Z
    exact Reads.and (fun _ _ _ => Iff.rfl) (reads_incident M r F Z)
  · rintro x ⟨⟨hx,he⟩,hh⟩
    exact ⟨few_tails M r F hf hh,tails_sub M F x,hx,he⟩
  intro x
  let Z := tails M F t x
  have hv : Z ⊆ F := tails_sub M F x
  have hv' : velocity r Z ≤ 2*n :=
    (sum_le_sum_of_subset_of_nonneg hv (fun _ _ _ => Nat.cast_nonneg _)).trans hu
  have h₀ : 0 ≤ velocity r Z := by unfold velocity;positivity
  have hd' : 0 < d := by linarith
  by_cases he : ¬ P → velocity r Z ≤ 20*a*n
  · obtain ⟨h₁,h₂⟩ := toll_bounds (L₀:=L₀) P ha hn hd h₀ hv' he
    rw [mul_comm _ (pr _),mul_assoc]
    by_cases hb : d*n ≤ velocity r Z
    · exact (pr_mono (B:=above M F s) (fun _ h => h.2.2.1)).trans
        (le_mul_of_one_le_right (pr_nn _) (h₂ hb))
    refine (pr_mono (B:=double M F Z s t) (fun _ h => h.2.2.2.resolve_left hb)).trans ?_
    exact (double_bound M F Z r _ (div_nonneg hl hn.le) (fun v h => hp v (hv h))).trans
      (mul_le_mul_of_nonneg_left h₁ (pr_nn _))
  have he' : pr (Q Z) = 0 := by simp [pr,Q,he,bit]
  rw [he']
  exact mul_nonneg (mul_nonneg (div_nonneg (toll_nn ha hd' _) hn.le) (pr_nn _)) h₀

end Barrier.ShortCut
