import Barrier.AllAxes

noncomputable section
namespace Barrier
open ErdosAsymptotic.Grid Finset

variable {V X : Type} [Fintype V] (q : Channel X V)
def collision (J : V → Prop) (s : ℕ) (w : Tuple V s) :=
  ¬ (unpack s w).Nodup ∧ ∀ v ∈ unpack s w, J v

omit [Fintype V] in
theorem unpack_length (s : ℕ) (w : Tuple V s) : (unpack s w).length = s := by
  induction s with
  | zero => rfl
  | succ s ih => obtain ⟨t,v⟩ := w; simp [unpack,ih]

theorem hit_list (J : V → Prop) (p : Law V) {d : ℝ} (hd : 0 ≤ d)
    (hp : ∀ v, J v → p.p v ≤ d) (L : List V) :
    p.avg (fun v => bit (v ∈ L ∧ J v)) ≤ L.length*d := by
  classical
  induction L with
  | nil => simp [bit]
  | cons u l ih =>
    have h : p.avg (fun v => bit (v = u ∧ J v)) ≤ d := by
      by_cases hu : J u
      · have e (v : V) : bit (v = u ∧ J v) = if v = u then 1 else 0 := by
          split
          · subst v; exact bit_pos ⟨rfl,hu⟩
          · exact bit_neg fun h => ‹v ≠ u› h.1
        simpa [Law.avg,e] using hp u hu
      · have e (v) : bit (v = u ∧ J v) = 0 := bit_neg fun h => hu (h.1 ▸ h.2)
        simpa [e] using hd
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm]
    refine le_trans ?_ (add_le_add h ih)
    rw [← Law.add]
    apply p.mono
    intro v
    by_cases hv : v ∈ u :: l ∧ J v
    · rw [bit_pos hv]
      rcases List.mem_cons.mp hv.1 with hh|hh
      · rw [bit_pos (And.intro hh hv.2)]
        exact le_add_of_nonneg_right (bit_nn _)
      · rw [bit_pos (And.intro hh hv.2)]
        exact le_add_of_nonneg_left (bit_nn _)
    · rw [bit_neg hv]; exact add_nonneg (bit_nn _) (bit_nn _)

theorem collision_bound (x : X) (J : V → Prop) {d : ℝ} (hd : 0 ≤ d)
    (hp : ∀ v, J v → (q.sample x).p v ≤ d) (k : ℕ) :
    prob ((channel q k).sample x) (collision J k) ≤ k^2*d := by
  induction k with
  | zero =>
    have e (w : Tuple V 0) : bit (collision J 0 w) = 0 :=
      bit_neg fun h => h.1 (by simp [unpack])
    simp [prob,e]
  | succ k ih =>
    have hh (w : Tuple V k) (v : V) : bit (collision J (k+1) (w,v)) ≤
        bit (collision J k w) + bit (v ∈ unpack k w ∧ J v) := by
      by_cases h : collision J (k+1) (w,v)
      · rw [bit_pos h]
        simp only [collision,unpack,List.forall_mem_cons,List.nodup_cons] at h
        by_cases hv : v ∈ unpack k w
        · rw [bit_pos (And.intro hv h.2.1)]; exact le_add_of_nonneg_left (bit_nn _)
        · have e : collision J k w := ⟨fun he => h.1 ⟨hv,he⟩,h.2.2⟩
          rw [bit_pos e]; exact le_add_of_nonneg_right (bit_nn _)
      · rw [bit_neg h]; exact add_nonneg (bit_nn _) (bit_nn _)
    have step (w : Tuple V k) :
        (q.sample x).avg (fun v => bit (collision J (k+1) (w,v))) ≤
          bit (collision J k w) + k*d := by
      have h := hit_list J (q.sample x) hd hp (unpack k w)
      rw [unpack_length] at h
      refine (Law.mono _ (hh w)).trans ?_
      rw [Law.add,Law.const]
      exact add_le_add le_rfl h
    change prob (((channel q k).tensor q).sample x) (fun z => collision J (k+1) (z.1,z.2)) ≤ _
    rw [Channel.tensor_sample,prob,Law.pair_avg]
    refine (Law.mono _ step).trans ?_
    rw [Law.add,Law.const,Nat.cast_succ]
    unfold prob at ih
    linarith [show 0 ≤ (k:ℝ)*d by positivity]

theorem collision_mass [Fintype X] (μ : Law X) (J : V → Prop) {d : ℝ} (hd : 0 ≤ d)
    (hp : ∀ x v, J v → (q.sample x).p v ≤ d) (k : ℕ) :
    (channel q k).base.avg (fun w => bit (collision J k w) * (channel q k).density μ w)
      ≤ k^2*d := by
  have hh := μ.mono fun x => collision_bound q x J hd (hp x) k
  unfold prob at hh
  rw [Law.const,Channel.density_change _ _ (fun w => bit (collision J k w))] at hh
  simpa only [mul_comm (bit _)] using hh

end Barrier
