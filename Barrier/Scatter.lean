import Barrier.Hall
import Barrier.Blocks
import Mathlib.Data.Fintype.Option

noncomputable section
namespace Barrier
open Finset ErdosAsymptotic.Grid

variable {V U ι : Type*} [Fintype V] [DecidableEq V] [Fintype U] [Nonempty U]

theorem true_pr {X : Type*} [Fintype X] [Nonempty X] :
    pr (fun _ : X => True) = 1 := by simp [pr,bit_pos True.intro]

theorem coord (v : V) (A : U → Prop) :
    pr (fun x : V → U => A (x v)) = pr A := by
  have h := box_inter (fun (_ : V) (_ : U) => True) (fun _ => A) {v}
  have he : box (fun (_ : V) (_ : U) => True) = fun _ => True := by ext; simp [box]
  simpa [he,probAt,true_pr] using h

variable [Fintype ι] [DecidableEq ι]

def share (D : Finset V) (i : ι) (y : V → Option ι) :=
  D.filter (fun v => y v = some i)

theorem one_share (small : Fintype.card ι ≤ 4) (D : Finset V) (hD : D.Nonempty) (i : ι) :
    1/10 ≤ pr (fun y : V → Option ι => D.card ≤ 10*(share D i y).card) := by
  let A (v : V) (y : V → Option ι) := y v = some i
  let T := fun _ : V → Option ι => True
  have hp (v : V) : 1/5 ≤ pr (fun y => T y ∧ A v y) := by
    simp only [A,T,true_and]
    rw [coord v (fun u => u = some i)]
    unfold pr E
    rw [sum_eq_single_of_mem (some i) (mem_univ _) (fun b _ hb => bit_neg hb),bit_pos rfl,
      Fintype.card_option]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (show Fintype.card ι+1 ≤ 5 by omega)
  have hh : (D.card/10 + 1/10*(D.card:ℝ)) * pr T ≤
      ∑ v ∈ D, pr (fun y => T y ∧ A v y) := by
    refine le_trans ?_ (sum_le_sum (fun v _ => hp v))
    rw [sum_const,nsmul_eq_mul,show pr T = 1 from true_pr]
    linarith
  have hn : 0 < (D.card:ℝ) := by exact_mod_cast card_pos.mpr hD
  have hu := count_tail D A T hn le_rfl (by positivity) hh
  rw [show pr T = 1 from true_pr,mul_one] at hu
  refine hu.trans (pr_mono ?_)
  rintro y ⟨_,hc⟩
  have eq : count D A y = ((share D i y).card:ℝ) := by
    unfold count share A
    rw [← sum_boole]
    exact sum_congr rfl (fun v _ => by by_cases h : y v = some i <;> simp [bit,h])
  rw [eq] at hc
  exact_mod_cast (show (D.card:ℝ) ≤ 10*((share D i y).card:ℝ) by linarith)

theorem scatter (small : Fintype.card ι ≤ 4) (D : ι → Finset V)
    (hd : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hD : ∀ i, (D i).Nonempty) :
    1 ≤ 10^Fintype.card ι * pr (fun y : V → Option ι =>
      ∀ i, (D i).card ≤ 10*(share (D i) i y).card) := by
  let R := fun (_ : V) (_ : Option ι) => True
  let P := fun (_ : ι) (_ : V → Option ι) => True
  let Q i (y : V → Option ι) := (D i).card ≤ 10*(share (D i) i y).card
  have hQ : ∀ i, Reads (fun v => v ∈ D i) (Q i) := by
    intro i x y he
    have e : share (D i) i x = share (D i) i y :=
      filter_congr fun v hv => by rw [he v hv]
    unfold Q
    rw [e]
  have hi (i : ι) : joint R (P i) ≤ 10 * joint R (Q i) := by
    simp [joint,R,box,P,true_pr]
    have hh : 1/10 ≤ pr (Q i) := one_share small _ (hD i) _
    linarith
  have hh := block_comparison R hd (P := P) (fun _ _ _ _ => Iff.rfl) hQ
    (fun _ => 10) (fun _ => by norm_num) hi univ
  simpa [joint,R,P,box,Q,true_pr] using hh

end Barrier
