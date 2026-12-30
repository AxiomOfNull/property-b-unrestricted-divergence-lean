import Barrier.Bits

noncomputable section
namespace Barrier.Sign
open Finset
variable {V I : Type}
def kernel (r : I → V → ℝ) (S : Finset V) (i j : I) :=
  ∏ v ∈ S, (1+r i v*r j v/4)

/-- Arbitrarily many independent signs. The carrier X is an iterated
product of booleans. Input densities are taken relative to fair signs. -/
theorem cube (r : I → V → ℝ) (hr : ∀ i v, (r i v)^2 ≤ 1) (S : Finset V) :
    ∃ (X : Type) (_ : Fintype X) (s : Screen I X (kernel r S)) (z : X → V → Bool),
      (∀ i x, s.L i x = ∏ v ∈ S, (1+r i v*sign (z x v))) ∧
      (∀ x, s.μ.p x = (1/2:ℝ)^S.card) ∧ Fintype.card X = 2^S.card ∧
      (∀ x y, (∀ v ∈ S, z x v = z y v) → x = y) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [show kernel r ∅ = (fun _ _ => 1) by ext; simp [kernel]]
    refine ⟨Unit,inferInstance,emptyScreen I,fun _ _ => false,?_⟩
    simp [emptyScreen,unitLaw]
  | @insert v S hv ih =>
    obtain ⟨X,_,s,z,hl,hm,hc,hz⟩ := ih
    let t := bitScreen (fun i => r i v) (fun i => hr i v)
    rw [show kernel r (insert v S) = (fun i j => (1+r i v*r j v/4)*kernel r S i j) by
      ext; simp [kernel,prod_insert hv]]
    refine ⟨Bool × X,inferInstance,tensorScreen t s,
      fun x u => if u = v then x.1 else z x.2 u,?_,?_,?_,?_⟩
    · intro i x
      rw [prod_insert hv]
      change (1+r i v*sign x.1)*s.L i x.2 = _
      simp only [hl,ite_true]
      exact congrArg (_ * ·) (prod_congr rfl fun w hw =>
        by rw [ite_eq_right (show w ≠ v from fun he => hv (he ▸ hw))])
    · intro x
      change (coin 0 (by norm_num)).p x.1 * s.μ.p x.2 = _
      rw [hm,card_insert_of_notMem hv,pow_succ' (1/2:ℝ) S.card,show (coin 0 (by norm_num)).p x.1 = 1/2 by
        cases x.1 <;> norm_num [coin]]
    · rw [Fintype.card_prod,Fintype.card_bool,hc,card_insert_of_notMem hv,pow_succ']
    · intro x y he
      refine Prod.ext (by simpa using he v (mem_insert_self _ _)) (hz _ _ fun w hw => ?_)
      have hne : w ≠ v := fun e => hv (e ▸ hw)
      simpa [hne] using he w (mem_insert_of_mem hw)

end Barrier.Sign
