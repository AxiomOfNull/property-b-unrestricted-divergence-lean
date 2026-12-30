import Barrier.Words

noncomputable section
namespace Barrier.Array
open ErdosAsymptotic.Grid Finset Real
variable {V X : Type} [DecidableEq V] [Fintype X] (μ : Law X) (E : X → Finset V)

def member (v : V) (x : X) := bit (v ∈ E x)
def occurs (s : ℕ) (w : Tuple V s) (x : X) := bit (∀ v ∈ unpack s w, v ∈ E x)
def inclusion (s : ℕ) (w : Tuple V s) := μ.avg (occurs E s w)
def marginal (v : V) := μ.avg (member E v)
def common (z : X × X) := ((E z.1 ∩ E z.2).card:ℝ)

omit [Fintype X] in
theorem bit_and (P Q : Prop) : bit (P ∧ Q) = bit P * bit Q := by
  by_cases hp : P
  · rw [bit_pos hp,one_mul,show (P ∧ Q) = Q by simp [hp]]
  · rw [bit_neg hp,zero_mul,bit_neg (fun h => hp h.1)]

omit [Fintype X] [DecidableEq V] in
theorem next (s : ℕ) (w : Tuple V s) (v : V) (x : X) :
    occurs E (s+1) (w,v) x = occurs E s w x * member E v x := by
  simp only [occurs,unpack,List.forall_mem_cons,member,bit_and,mul_comm]

omit [DecidableEq V] in
theorem inc_sq (s) (w : Tuple V s) :
    inclusion μ E s w ^ 2 = (μ.pair μ).avg (fun z => occurs E s w z.1 * occurs E s w z.2) := by
  simp only [inclusion,sq,Law.pair_avg,Law.mul,Law.mul']

variable [Fintype V]
def tailSq (J : V → Prop) (n : ℝ) (s : ℕ) (L : ℝ) : ℝ :=
  ∑ w : Tuple V s, bit (valid J s w ∧ L < n^s * inclusion μ E s w) * inclusion μ E s w ^ 2

def high (μ : Law X) (E : X → Finset V) (n δ : ℝ) : Finset V := by
  classical exact univ.filter (fun v => δ/n ≤ marginal μ E v)

omit [DecidableEq V] in
theorem is_high (n δ : ℝ) (v : V) :
    v ∈ high μ E n δ ↔ δ/n ≤ marginal μ E v := by
  classical simp [high]

omit [Fintype X] in
theorem sum_member (S : Finset V) : ∑ v, bit (v ∈ S) = S.card := by
  have he (v) : bit (v ∈ S) = if v ∈ S then (1:ℝ) else 0 := by
    split
    · exact bit_pos ‹_›
    · exact bit_neg ‹_›
  simp_rw [he]
  rw [← sum_filter]
  simp

theorem marginal_sum {n : ℝ} (hs : ∀ x, ((E x).card:ℝ) ≤ n) :
    ∑ v, marginal μ E v ≤ n := by
  unfold marginal
  rw [← μ.sum univ (fun x v => member E v x)]
  refine (μ.mono (g := fun _ => n) fun x => ?_).trans_eq (μ.const _)
  simpa only [member,sum_member] using hs x

theorem high_size {n δ : ℝ} (hn : 0 < n) (_hd : 0 < δ)
    (hs : ∀ x, ((E x).card:ℝ) ≤ n) :
    ((high μ E n δ).card:ℝ) * (1 / ((2/δ) * n^2)) ≤ 1/2 := by
  have h : ((high μ E n δ).card:ℝ) * (δ/n) ≤ n := by
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum fun v hv => (is_high μ E n δ v).mp hv).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_).trans (marginal_sum μ E hs)
    exact fun _ _ _ => μ.nonneg fun _ => bit_nn _
  field_simp at h ⊢
  linarith

omit [Fintype X] in
theorem member_sum (z) :
    ∑ v, member E v z.1 * member E v z.2 = common E z := by
  simp only [member,← bit_and,← mem_inter,sum_member,common]

omit [Fintype X] in
theorem full_sum (s : ℕ) (z : X × X) :
    ∑ w : Tuple V s, occurs E s w z.1 * occurs E s w z.2 = common E z ^ s := by
  induction s with
  | zero =>
    change ∑ w : Unit, occurs E 0 w z.1 * occurs E 0 w z.2 = _
    simp [occurs,unpack,bit]
  | succ s ih =>
    change ∑ w : Tuple V s × V, occurs E (s+1) w z.1 * occurs E (s+1) w z.2 = _
    rw [Fintype.sum_prod_type]
    simp only [next,mul_mul_mul_comm (occurs E s _ z.1) (member E _ z.1)
      (occurs E s _ z.2) (member E _ z.2),← mul_sum,member_sum E z,← sum_mul,ih,pow_succ]

end Barrier.Array
