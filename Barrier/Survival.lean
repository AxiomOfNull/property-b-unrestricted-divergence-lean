import Barrier.Collision
import Barrier.Clipping

noncomputable section
namespace Barrier.Channel
open Finset ErdosAsymptotic.Grid

variable {V X : Type} [Fintype V] (q : Channel X V) (P : V → ℕ)
def retain (J : V → Prop) (ρ : ℝ) (v : V) := J v ∧ ρ ≤ q.space.mass P (P v)

theorem collapsed_bound (x v) {ρ : ℝ} (hr : 0 < ρ) (hv : ρ ≤ q.space.mass P (P v)) :
    (q.collapse P).g x v ≤ 1/ρ := by
  change (q.space.part P v).avg (q.g x) ≤ _
  rw [le_div_iff₀ hr]
  have hh : 0 ≤ (q.space.part P v).avg (q.g x) := Law.nonneg _ (q.nn _)
  refine (mul_le_mul_of_nonneg_left hv hh).trans ?_
  rw [← q.norm x,Law.avg,Law.avg,sum_mul]
  refine sum_le_sum fun u _ => ?_
  by_cases h : P u = P v
  · simp only [Base.part,h,ite_true]
    rw [mul_right_comm,div_mul_cancel₀ _ (q.space.mass_pos _ _).ne']
    exact le_rfl
  · simp only [Base.part,h,ite_false,zero_div,zero_mul]
    exact mul_nonneg (q.base.nn _) (q.nn _ _)

theorem word_bound (x) {ρ : ℝ} (hr : 0 < ρ) (J : V → Prop)
    (k : ℕ) (w : Tuple V k) (h : ∀ v ∈ unpack k w, q.retain P J ρ v) :
    (channel (q.collapse P) k).g x w ≤ (1/ρ)^k := by
  induction k with
  | zero => rw [pow_zero]; exact le_rfl
  | succ k ih =>
    obtain ⟨w,v⟩ := w
    rw [unpack,List.forall_mem_cons] at h
    rw [g_next,pow_succ]
    exact mul_le_mul (ih w h.2) (q.collapsed_bound P x v hr h.1.2)
      (Channel.nn _ _ _) (by positivity)

theorem preserve (J : V → Prop) (hj : ∀ v u, P v = P u → J v → J u) (ρ : ℝ)
    (k : ℕ) (w t : Tuple V k) (hw : ∀ v ∈ unpack k w, q.retain P J ρ v)
    (h : (q.walk P k w).p t ≠ 0) :
    ∀ u ∈ unpack k t, q.retain P J ρ u := by
  induction k with
  | zero => simp [unpack]
  | succ k ih =>
    obtain ⟨w,v⟩ := w
    obtain ⟨t,u⟩ := t
    rw [unpack,List.forall_mem_cons] at hw ⊢
    change (q.walk P k w).p t * (q.space.part P v).p u ≠ 0 at h
    have h₁ := left_ne_zero_of_mul h
    have h₂ := right_ne_zero_of_mul h
    have he : P u = P v := by
      by_contra hh
      simp [Base.part,hh] at h₂
    exact ⟨⟨hj _ _ he.symm hw.1.1,he.symm ▸ hw.1.2⟩,ih w t hw.2 h₁⟩

variable [Fintype X] (μ : Law X)
def deviation (J : V → Prop) (k : ℕ) :=
  (channel q k).base.avg (fun w => ErdosAsymptotic.Grid.bit (valid J k w) *
    ((channel q k).density μ w - (channel (q.collapse P) k).density μ w)^2)

theorem project_error (J : V → Prop) (hj : ∀ v u, P v = P u → J v → J u)
    {ρ M d : ℝ} (hr : 0 < ρ) (hM : 0 < M) (hd : 0 ≤ d)
    (hp : ∀ x v, J v → (q.sample x).p v ≤ d) (k : ℕ) :
    q.deviation P μ (q.retain P J ρ) (k+1) ≤
    4*(2*test μ q J (k+1) M + 4^k*(4*M^2*q.smoothLoss P μ k M) +
      (1/ρ)^(k+1)*(((k+1:ℕ):ℝ)^2*d)) := by
  let G := valid (q.retain P J ρ) (k+1)
  let F := (channel q (k+1)).density μ
  have hg (w) (hw : G w) : (q.walk P (k+1) w).avg F ≤ (1/ρ)^(k+1) := by
    unfold F
    rw [walk_density]
    exact (μ.mono fun x => q.word_bound P x hr J _ w hw.2).trans_eq (μ.const _)
  have hs (w) (hw : G w) (t) (ht : (q.walk P (k+1) w).p t ≠ 0) (h : ¬G t) :
      collision J (k+1) t := by
    have he := q.preserve P J hj ρ _ w t hw.2 ht
    exact ⟨fun h' => h ⟨h',he⟩,fun v hv => (he v hv).1⟩
  have hc := unclip _ _ (q.stationary P (k+1)) F G _ hM (by positivity : 0 ≤ (1/ρ)^(k+1))
    (density_nn _ _) hg hs
  unfold F at hc
  simp_rw [walk_density] at hc
  refine hc.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (q.smoothed P μ k hM))
    (mul_le_mul_of_nonneg_left (collision_mass q μ J hd hp _) (by positivity))) (by norm_num))
  refine Law.mono _ fun w => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  by_cases h : G w ∧ M < F w
  · rw [bit_pos h,bit_pos (And.intro (show valid J (k+1) w from
      ⟨h.1.1,fun v hv => (h.1.2 v hv).1⟩) h.2)]
  · rw [bit_neg h]; exact bit_nn _

end Barrier.Channel
