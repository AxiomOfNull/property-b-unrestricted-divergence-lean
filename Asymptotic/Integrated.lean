module
public import Asymptotic.Deletion
public import Asymptotic.Rare

@[expose] public section
noncomputable section
open Finset
namespace ErdosAsymptotic
variable {α ι : Type*} [DecidableEq α]

namespace Prefix

/-- Coordinate losses with the plant kept fixed. -/
def fixedLoss (T : Finset α) (F : Finset α → ℝ) (S : Finset α) :=
  ∑ x ∈ S \ T, (F S - F (S.erase x))

theorem fixedLoss_eq (T : Finset α) (F : Finset α → ℝ) (S : Finset α)
    (h : ∀ x ∈ S, x ∉ T) :
    fixedLoss T F (S ∪ T) = loss (fun R => F (R ∪ T)) S := by
  have hu : (S ∪ T) \ T = S := by
    ext x
    simp only [mem_sdiff, mem_union]
    exact ⟨fun hx => hx.1.resolve_right hx.2, fun hx => ⟨Or.inl hx, h x hx⟩⟩
  unfold fixedLoss loss
  rw [hu]
  refine sum_congr rfl fun x hx => ?_
  have he : (S ∪ T).erase x = S.erase x ∪ T := by
    ext y
    simp only [mem_erase, mem_union]
    have hne : y ∈ T → y ≠ x := fun hy e => h x hx (e ▸ hy)
    tauto
  rw [he]

theorem planted_loss (p : ℝ) (V : Finset α) (I : Finset ι) (U : ι → Finset α)
    (hU : ∀ i ∈ I, U i ⊆ V) (F : ι → Finset α → ℝ) :
    avg p V (fun S => ∑ i ∈ I, if U i ⊆ S then fixedLoss (U i) (F i) S else 0) =
      ∑ i ∈ I, p ^ (U i).card *
        avg p (V \ U i) (loss (fun R => F i (R ∪ U i))) := by
  rw [plant_joint p V I U hU (fun i => fixedLoss (U i) (F i))]
  refine sum_congr rfl fun i _ => congrArg (fun z => p ^ (U i).card * z) ?_
  refine sum_congr rfl fun S hS => ?_
  have hs : ∀ x ∈ S, x ∉ U i := fun x hx => (mem_sdiff.mp (mem_powerset.mp hS hx)).2
  dsimp only
  rw [fixedLoss_eq _ _ _ hs]

/-- Integrated transfer for an arbitrary family of potentials.
The coefficient cap is imposed on each plant separately, before telescoping.
This does not condition a derivative on the identity of a selected witness. -/
theorem integrated_transfer (V : Finset α) (I : Finset ι) (U : ι → Finset α)
    (hU : ∀ i ∈ I, U i ⊆ V) (F : ι → Finset α → ℝ)
    (hm : ∀ i ∈ I, Monotone (F i))
    (h0 : ∀ i ∈ I, ∀ S, 0 ≤ F i S) (h1 : ∀ i ∈ I, ∀ S, F i S ≤ 1)
    {N b : ℝ} (hb : 0 ≤ b) (hbV : 2*(V.card : ℝ) ≤ b)
    (n : ℕ) (hN : b+n ≤ N) (hN0 : 0 < N)
    (g : ℕ → ℝ) (B : ι → ℝ) (hB : ∀ i ∈ I, 0 ≤ B i)
    (hcap : ∀ j < n, ∀ i ∈ I, g j * ((b+j+1)/N)^(U i).card ≤ B i) :
    (∑ j ∈ range n, g j * avg ((b+j+1)/N) V
      (fun S => ∑ i ∈ I, if U i ⊆ S then fixedLoss (U i) (F i) S else 0)) ≤
      ∑ i ∈ I, B i * (2*N) := by
  simp_rw [planted_loss _ V I U hU F, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  let G := fun R => F i (R ∪ U i)
  have hG : Monotone G := fun _ _ h => hm i hi (union_subset_union h (Subset.refl _))
  have hsmall : 2*((V \ U i).card : ℝ) ≤ b := by
    have hc : ((V \ U i).card : ℝ) ≤ V.card :=
      Nat.cast_le.mpr (card_le_card sdiff_subset)
    linarith
  have hsum := grid_sum (V \ U i) hG (fun S => h0 i hi _) (fun S => h1 i hi _)
    hb hsmall n hN hN0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (hB i hi))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.mp hj
  have hjR : (j : ℝ)+1 ≤ n := by exact_mod_cast hj'
  have hp : (b+j+1)/N ≤ 1 := (div_le_one hN0).mpr (by linarith)
  have hnn : 0 ≤ avg ((b+j+1)/N) (V \ U i) (loss G) :=
    (avg_const _ _ 0).symm.trans_le (avg_mono (by positivity) hp fun S _ => loss_nonneg hG S)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hcap j hj' i hi) hnn

end Prefix

namespace Distance
open Prefix

def penalty (I : Finset ι) (U : ι → Finset α) (s : ℝ) (S : Finset α) :=
  min 1 ((rare (I.filter (fun a => U a ⊆ S)) U S / s)^2)

def score (I : Finset ι) (U : ι → Finset α) (s : ℝ) (i : ι) (S : Finset α) :=
  potential s (mass I U (U i) S)

theorem charge_sum (I : Finset ι) (U : ι → Finset α) (S : Finset α)
    {w : ℕ} (hw : ∀ i ∈ I, (U i).card = w) {s : ℝ} (hs : 0 < s) :
    s * penalty I U s S ≤ 16 * ∑ i ∈ I,
      if U i ⊆ S then fixedLoss (U i) (score I U s i) S else 0 := by
  let J := I.filter (fun a => U a ⊆ S)
  rw [← sum_filter]
  have h : (J.card : ℝ) * (s * penalty I U s S) ≤
      J.card * (16 * ∑ i ∈ J, fixedLoss (U i) (score I U s i) S) := by
    rw [← nsmul_eq_mul, ← sum_const, mul_sum, mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hi' := (mem_filter.mp hi).1
    have hd := dense_charge I U (U i) S (fun j hj => (hw j hj).trans (hw i hi').symm) hs
    rw [mul_left_comm, ← mul_assoc 16]
    exact hd
  by_cases he : J = ∅
  · change s * min 1 ((rare J U S / s)^2) ≤ 16 * ∑ i ∈ J, _
    simp [he, rare, uses]
  · exact le_of_mul_le_mul_left h (Nat.cast_pos.mpr (card_pos.mpr (ne_empty_iff_nonempty.mp he)))

/-- Grid-integrated ordinary dense penalty. The prefactor g may depend on the
grid point. Its product with each plant's probability must be bounded by B. -/
theorem integrated_dense (V : Finset α) (I : Finset ι) (U : ι → Finset α)
    (hU : ∀ i ∈ I, U i ⊆ V) {w : ℕ} (hw : ∀ i ∈ I, (U i).card = w)
    {s : ℝ} (hs : 0 < s) {N b : ℝ} (hb : 0 ≤ b) (hbV : 2*(V.card : ℝ) ≤ b)
    (n : ℕ) (hN : b+n ≤ N) (hN0 : 0 < N)
    (g : ℕ → ℝ) (hg : ∀ j < n, 0 ≤ g j) {B : ℝ} (hB : 0 ≤ B)
    (hcap : ∀ j < n, g j * ((b+j+1)/N)^w ≤ B) :
    s * ∑ j ∈ range n, g j * avg ((b+j+1)/N) V (penalty I U s) ≤
      32 * I.card * B * N := by
  have hm : ∀ i ∈ I, Monotone (score I U s i) := by
    intro i _ S T h
    exact potential_mono hs (mass_nonneg _ _ _ _) (mass_mono _ _ _ h)
  have h0 : ∀ i ∈ I, ∀ S, 0 ≤ score I U s i S := by
    intro i _ S
    exact div_nonneg (mass_nonneg _ _ _ _) (add_nonneg hs.le (mass_nonneg _ _ _ _))
  have h1 : ∀ i ∈ I, ∀ S, score I U s i S ≤ 1 := by
    intro i _ S
    exact (div_le_one (add_pos_of_pos_of_nonneg hs (mass_nonneg _ _ _ _))).mpr
      (le_add_of_nonneg_left hs.le)
  have htr := integrated_transfer V I U hU (score I U s) hm h0 h1 hb hbV n hN hN0
    g (fun _ => B) (fun _ _ => hB) (fun j hj i hi => by rw [hw _ hi]; exact hcap _ hj)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left htr (by norm_num : (0:ℝ) ≤ 16)).trans_eq
    (by rw [sum_const, nsmul_eq_mul]; ring))
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.mp hj
  have hjR : (j : ℝ)+1 ≤ n := by exact_mod_cast hj'
  have hp : (b+j+1)/N ≤ 1 := (div_le_one hN0).mpr (by linarith)
  rw [mul_left_comm s, mul_left_comm 16, ← avg_scale _ s, ← avg_scale _ 16]
  exact mul_le_mul_of_nonneg_left (avg_mono (by positivity) hp
    (fun S _ => charge_sum I U S hw hs)) (hg j hj')

end Distance
end ErdosAsymptotic
