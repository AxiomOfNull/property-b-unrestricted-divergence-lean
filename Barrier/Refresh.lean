import Barrier.Record

noncomputable section
namespace Barrier.Law
open Finset Function
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I]

def exchange (i : I) : ((I → X) × X) ≃ ((I → X) × X) where
  toFun z := (update z.1 i z.2,z.1 i)
  invFun z := (update z.1 i z.2,z.1 i)
  left_inv z := by simp
  right_inv z := by simp

theorem refresh (q : Law X) (i : I) (f : (I → X) → ℝ) :
    (q.iid I).avg f =
    (q.iid I).avg (fun w => q.avg (fun a => f (update w i a))) := by
  let ν := (q.iid I).pair q
  have he (z : (I → X) × X) : ν.p (exchange i z) = ν.p z := by
    change (∏ j, q.p ((update z.1 i z.2) j)) * q.p (z.1 i) =
      (∏ j, q.p (z.1 j)) * q.p z.2
    rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase univ (fun j => q.p (z.1 j)) (mem_univ i)]
    have h : ∏ j ∈ univ.erase i, q.p (update z.1 i z.2 j) =
        ∏ j ∈ univ.erase i, q.p (z.1 j) := prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]
    rw [h,update_self]
    ring
  have h : ν.avg (fun z => f (exchange i z).1) = ν.avg (fun z => f z.1) := by
    refine Fintype.sum_equiv (exchange i) _ _ ?_
    intro z
    rw [he]
  simpa only [ν,pair_avg,const,exchange,Equiv.coe_fn_mk] using h.symm

theorem refresh_pair (p : Law X) (q : Law Y) (i j : I)
    (f : (I → X) → (I → Y) → ℝ) :
    (p.iid I).avg (fun u => (q.iid I).avg (f u)) =
    (p.iid I).avg (fun u => (q.iid I).avg (fun v => p.avg (fun a => q.avg
      (fun b => f (update u i a) (update v j b))))) := by
  rw [refresh p i]
  congr 1
  funext u
  rw [commute (q.iid I) p (fun v a => q.avg (fun b => f (update u i a) (update v j b)))]
  congr 1
  funext a
  exact refresh q j (f _)

end Barrier.Law
