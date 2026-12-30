import Barrier.Reduce

noncomputable section
namespace Barrier.Restrict
open Real Finset ErdosAsymptotic.Grid
variable {V I : Type} [DecidableEq V] [Fintype I]

namespace Board
variable {q : Rates} {s : Board V I}
def mass (q : Rates) (s : Board V I) (c : Bool) (P : I → Prop) :=
  ∑ i, (s.side q.z c).w i * bit (P i)

theorem width_eq (h : s.Sound q.n) (i : I) :
    s.width q i = ∑ v ∈ s.edge i, if v ∈ s.fresh then (1:ℝ) else q.R := by
  have he : (s.edge i).card = (s.edge i ∩ s.fresh).card + (s.edge i \ s.fresh).card :=
    (card_inter_add_card_sdiff _ _).symm
  have he' : (s.edge i).filter (· ∈ s.fresh) = s.edge i ∩ s.fresh := by ext;simp
  have he'' : (s.edge i).filter (· ∉ s.fresh) = s.edge i \ s.fresh := by ext;simp
  rw [width,h.count,he,sum_ite,he',he'']
  simp only [sum_const,nsmul_eq_mul,Nat.cast_add]
  ring

theorem used_le (h : s.Sound q.n) (i : I) : s.used q i ≤ q.n := by
  have hm : ((s.edge i \ s.fresh).card:ℝ) ≤ (s.edge i).card :=
    Nat.cast_le.mpr (card_le_card sdiff_subset)
  unfold used
  linarith only [hm,h.count i]

theorem outliers (h : s.Reduced q) (c : Bool) (w : ℝ) :
    s.mass q c (fun i => w ≤ |s.width q i-q.n|) ≤
      5/2 * exp (q.tax*q.n - q.t*w) := by
  rw [← neg_sub (q.t*w),exp_neg,← div_eq_mul_inv]
  apply (le_div_iff₀ (exp_pos _)).mpr
  refine le_trans ?_ (h.budget c)
  rw [mass,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ((s.side q.z c).nn i)
  by_cases hi : w ≤ |s.width q i-q.n|
  · rw [bit_pos hi,one_mul]
    have hp := mul_le_mul_of_nonneg_right hi q.tau.le
    have hu := mul_le_mul_of_nonneg_left (used_le h.sound i) (show 0 ≤ q.tax by unfold Rates.tax;positivity)
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg q.price_pos.le (h.sound.second i)))
    rcases le_total q.n (s.width q i) with hs|hs
    · rw [abs_of_nonneg (sub_nonneg.mpr hs)] at hp
      refine le_trans ?_ (le_add_of_nonneg_right (exp_pos _).le)
      apply exp_le_exp.mpr; unfold power; linarith
    rw [abs_of_nonpos (sub_nonpos.mpr hs)] at hp
    refine le_trans ?_ (le_add_of_nonneg_left (exp_pos _).le)
    apply exp_le_exp.mpr; unfold power; linarith
  rw [bit_neg hi,zero_mul]
  exact toll_nn h.sound i

theorem pair_cost (h : s.Reduced q) (c : Bool) :
    q.price * (∑ i, (s.side q.z c).w i * s.two i) ≤ 5/2 := by
  refine le_trans ?_ (h.budget c)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (add_nonneg (exp_pos _).le (exp_pos _).le)) ((s.side q.z c).nn i)

theorem protected_heavy (h : s.Reduced q) (c : Bool) {k : ℝ} (hk : 0 < k) :
    s.mass q c (fun i => 2*k ≤ s.one i+s.two i) ≤
      5/2*exp (25/2-q.a*k/(8*q.θ)) + (5/2)/(q.price*k) := by
  have hc := h.few c k
  let w := (s.side q.z c).w
  have hl : (∑ i, w i * (s.two i / k)) ≤ (5/2)/(q.price*k) := by
    have hp := q.price_pos
    apply (le_div_iff₀ (mul_pos hp hk)).mpr
    simp only [div_eq_mul_inv,← mul_assoc,← sum_mul]
    convert pair_cost h c using 1
    · unfold w;field_simp
    norm_num
  refine le_trans ?_ (add_le_add hc hl)
  unfold mass rare
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  change w i * _ ≤ w i * bit (k ≤ s.one i) + w i * _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ ((s.side q.z c).nn i)
  have hn := div_nonneg (h.sound.second i) hk.le
  by_cases hi : 2*k ≤ s.one i+s.two i
  · rw [bit_pos hi]
    by_cases hg : k ≤ s.one i
    · rw [bit_pos hg]; linarith
    rw [bit_neg hg,zero_add]
    exact (one_le_div hk).mpr (by linarith)
  rw [bit_neg hi];exact add_nonneg (bit_nn _) hn

end Board
end Barrier.Restrict
