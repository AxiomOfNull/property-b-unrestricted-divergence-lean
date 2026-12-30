import Barrier.InsidePrice

noncomputable section
namespace Barrier.Rows
open Finset ErdosAsymptotic.Grid
open scoped Classical
variable {V R ι : Type} [Fintype V] [DecidableEq V] {D : ℕ} [NeZero D]
    (M : System V (Fin D) R) (F : Finset V)

open Triples Plant
variable {r b : V → ℕ} {n Q H e : ℝ} {L : ℕ} {hn : 0 < velocity r F}

open ErdosAsymptotic.Colour
variable {s t u j : ℕ}

variable {x y : V → Fin D} {d h g : ℕ} {a v : V}

theorem peak_copy (he : ∀ v, v ∉ F → x v = y v) (hp : Peak M F d h a v x) :
    Peak M F d h a v y := by
  obtain ⟨hd,hv,i,hi,hc,hm,hz⟩ := hp
  refine ⟨?_,hv,i,hi,hc,hm,fun z hz' ho hn => ?_⟩
  · unfold stamp; rw [← he v hv];exact hd
  unfold stamp;rw [← he z ho,← he v hv];exact hz z hz' ho hn

theorem long_copy {l : ι → ℕ} {a : ι → V} (he : ∀ v, v ∉ F → x v = y v)
    (hp : Long M F d u g l a x) : Long M F d u g l a y := by
  obtain ⟨v,hv,hh⟩ := hp
  refine ⟨v,hv,fun i => ⟨peak_copy M F he (hh i).1,fun hu => ?_⟩⟩
  have heq (z) (hz : z ∉ F) : stamp M x z = stamp M y z := by unfold stamp;rw [he _ hz]
  rw [← heq _ (hh i).1.2.1] at hu
  obtain ⟨W,hw,ht⟩ := (hh i).2 hu
  refine ⟨W,hw,fun z hz => ?_⟩
  obtain ⟨ha,hb,hc⟩ := ht z hz
  rw [← heq z hb.2.1]
  exact ⟨ha,peak_copy M F he hb,hc⟩

theorem long_reads (l : ι → ℕ) (a : ι → V) :
    Reads (fun v => v ∉ F) (Long M F d u g l a) :=
  fun _ _ he => ⟨long_copy M F he,long_copy M F fun v hv => (he v hv).symm⟩

theorem opp_reads (r : V → ℕ) (β : ℝ) :
    Reads (fun v => v ∉ F) (fun x => Opportunity M F r u g x ≤ β) := by
  intro x y he
  have hy : box (fiber M F u x) y := by
    intro v hv
    rw [he v hv]
  dsimp only
  rw [opportunity_fixed M F hy]

theorem caught_reads {K : Finset V} (hk : K ⊆ F) :
    Reads (fun v => ¬ v ∉ F) (Caught M F s t u j K) := by
  intro x y he
  have hh v (hv : v ∈ F) : stamp M x v = stamp M y v := by
    unfold stamp;rw [he v (not_not.mpr hv)]
  have heq : group F (stamp M x) t = group F (stamp M y) t :=
    filter_congr fun v hv => by rw [hh v hv]
  unfold Caught
  rw [heq]
  exact and_congr (min_reads M F _ x y he) (and_congr Iff.rfl
    (forall_congr' fun v => forall_congr' fun hv => by rw [hh v (hk hv)]))

variable [Fintype ι] [DecidableEq ι]
def selected (s t u j : ℕ) (P : (ι → V) → (V → Fin D) → Prop) (x : V → Fin D) :=
  ∃ a : ι → V, Function.Injective a ∧ (∀ i, a i ∈ F) ∧
    Caught M F s t u j (univ.image a) x ∧ P a x

theorem select_upper (ht : Band M b r L) (hs : s < u) (hu : u ≤ L)
    (hn : 0 < velocity r F) (P : (ι → V) → (V → Fin D) → Prop)
    (hr : ∀ a, Reads (fun v => v ∉ F) (P a)) :
    pr (selected M F s t u j P) ≤ insidePrice M F r s t u j (Fintype.card ι) *
      ((drawLaw F r hn).iid ι).avg (fun a => pr (P a)) := by
  let B := univ.filter fun a : ι → V => Function.Injective a ∧ (∀ i, a i ∈ F)
  let Q (a : ι → V) x := P a x ∧ Caught M F s t u j (univ.image a) x
  refine le_trans (union_bound (I:=B) (Q:=Q) ?_) ?_
  · rintro x ⟨a,hi,ha,hc,hp⟩
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,hi,ha⟩,hp,hc⟩
  rw [Law.avg,mul_sum]
  have hz := inside_nonneg M F r s t u j (Fintype.card ι)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ B)
    (fun a _ _ => mul_nonneg hz (mul_nonneg (((drawLaw F r hn).iid ι).nn _) (pr_nn _))))
  refine sum_le_sum fun a ha => ?_
  obtain ⟨hi,hf⟩ := (mem_filter.mp ha).2
  have hsub : univ.image a ⊆ F := image_subset_iff.mpr fun i _ => hf i
  change pr (Q a) ≤ _
  unfold Q
  rw [separate (hr a) (caught_reads M F hsub),mul_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (inside M F ht hs hu hn a hi hf) (pr_nn _)

end Barrier.Rows
