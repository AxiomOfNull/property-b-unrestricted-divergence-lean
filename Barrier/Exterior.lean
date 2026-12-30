import Barrier.History
import Asymptotic.Split

noncomputable section
namespace Barrier
open Finset ErdosAsymptotic.Grid
variable {V U H : Type*} [Fintype V] [DecidableEq V] [Fintype U] [Nonempty U]

def Reads (S : V → Prop) (A : (V → U) → Prop) :=
  ∀ x y, (∀ v, S v → x v = y v) → (A x ↔ A y)

omit [Fintype V] [DecidableEq V] [Fintype U] [Nonempty U] in
theorem Reads.and {S : V → Prop} {A B : (V → U) → Prop}
    (ha : Reads S A) (hb : Reads S B) : Reads S (fun x => A x ∧ B x) :=
  fun x y h => and_congr (ha x y h) (hb x y h)

omit [Fintype V] [DecidableEq V] [Fintype U] [Nonempty U] in
theorem Reads.neg {S : V → Prop} {A : (V → U) → Prop}
    (ha : Reads S A) : Reads S (fun x => ¬ A x) :=
  fun x y h => not_congr (ha x y h)

omit [Fintype V] [DecidableEq V] [Fintype U] [Nonempty U] in
def switch (S : V → Prop) [DecidablePred S] : ((V → U) × (V → U)) ≃ ((V → U) × (V → U)) where
  toFun p := (fun v => if S v then p.1 v else p.2 v, fun v => if S v then p.2 v else p.1 v)
  invFun p := (fun v => if S v then p.1 v else p.2 v, fun v => if S v then p.2 v else p.1 v)
  left_inv p := by ext v <;> by_cases h : S v <;> simp [h]
  right_inv p := by ext v <;> by_cases h : S v <;> simp [h]

theorem pr_rect {X Y : Type*} [Fintype X] [Fintype Y] (A : X → Prop) (B : Y → Prop) :
    pr (fun z : X × Y => A z.1 ∧ B z.2) = pr A * pr B := by
  have hb (x : X) (y : Y) : bit (A x ∧ B y) = bit (A x) * bit (B y) := by
    by_cases hx : A x <;> by_cases hy : B y <;> simp [bit,hx,hy]
  unfold pr E
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,div_mul_div_comm,sum_mul]
  simp_rw [hb,mul_sum]

theorem separate {S : V → Prop} {A B : (V → U) → Prop}
    (ha : Reads S A) (hb : Reads (fun v => ¬ S v) B) :
    pr (fun x => A x ∧ B x) = pr A * pr B := by
  classical
  let Ω := V → U
  have hone : pr (fun _ : Ω => True) = 1 := by simp [pr, bit_pos True.intro]
  have eq := pr_rect (fun x => A x ∧ B x) (fun _ : Ω => True)
  rw [hone,mul_one] at eq
  rw [← eq, ← pr_rect]
  unfold pr E
  rw [← Equiv.sum_comp (switch S (U := U))]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  have h1 := ha ((switch S z).1) z.1 (fun v h => by simp [switch,h])
  have h2 := hb ((switch S z).1) z.2 (fun v h => by simp [switch,h])
  simp only [h1,h2,and_true]

theorem fiber_pos {X Y : Type*} [Fintype X] (f : X → Y) (x : X) :
    0 < pr (fun y => f y = f x) := by
  classical
  have : Nonempty X := ⟨x⟩
  apply div_pos _ (by positivity)
  exact sum_pos' (fun _ _ => bit_nn _) ⟨x,mem_univ x, by simp [bit]⟩

def obs (r : ℕ → V → U → H) (i : ℕ) (x : V → U) : V → H := fun v => r i v (x v)
def part (S : V → Prop) (r : ℕ → V → U → H) (i : ℕ) (x : V → U) : Subtype S → H :=
  fun v => r i v.val (x v.val)

omit [Fintype V] [DecidableEq V] [Fintype U] [Nonempty U] in
theorem part_reads (S : V → Prop) (r : ℕ → V → U → H) (i : ℕ) (x : V → U) :
    Reads S (fun y => part S r i y = part S r i x) := by
  intro y z h
  have eq : part S r i y = part S r i z := funext fun v => by simp [part,h _ v.property]
  simp only [eq]

theorem high_lift (S : V → Prop) (r : ℕ → V → U → H) (i : ℕ) (x : V → U)
    (B D : (V → U) → Prop) (hD : Reads S D) (hsub : ∀ y, D y → B y) (τ : ℝ)
    (h : High (part S r i) D τ x) : High (obs r i) B τ x := by
  let A y := part S r i y = part S r i x
  let T := fun v => ¬ S v
  let J y := part T r i y = part T r i x
  have hA : Reads S A := part_reads _ _ _ _
  have hJ : Reads (fun v => ¬ S v) J := part_reads _ _ _ _
  have hj : 0 < pr J := fiber_pos (part T r i) x
  have split (y) : obs r i y = obs r i x ↔ A y ∧ J y := by
    constructor
    · intro eq
      exact ⟨funext fun v => congrFun eq v.val, funext fun v => congrFun eq v.val⟩
    · rintro ⟨hs,ht⟩
      funext v
      by_cases hv : S v
      · exact congrFun hs ⟨v,hv⟩
      · exact congrFun ht ⟨v,hv⟩
  unfold High
  rw [pr_congr split, separate hA hJ, ← mul_assoc]
  refine (mul_lt_mul_of_pos_right h hj).trans_le ?_
  rw [← separate (hA.and hD) hJ]
  exact pr_mono fun y hy => ⟨(split y).mpr ⟨hy.1.1,hy.2⟩, hsub y hy.1.2⟩

end Barrier
