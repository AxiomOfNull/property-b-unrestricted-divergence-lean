import Barrier.RowDrift

noncomputable section
namespace Barrier.Restrict
open Real Finset ErdosAsymptotic.Grid
variable {V I : Type} [DecidableEq V] [Fintype I]

namespace Board
variable {q : Rates} {s : Board V I} {x y : V}

theorem pair_drift (h : s.Sound q.n) (hne : x ≠ y) (c : Bool)
    (ha : through (s.side q.z c) (s.hit x) ≤ q.a)
    (hb : through (s.side q.z c) (s.hit y) ≤ q.a) :
    avg q.θ ((s.keep₂ x y).bill q c) ((s.paint₂ x y c).bill q c)
      ((s.paint₂ x y (!c)).bill q c) ≤ s.bill q c + q.d/8 := by
  let k := fun i => bit (s.hit x i) + bit (s.hit y i)
  have hm : Motion q s (s.keep₂ x y) (s.paint₂ x y c) (s.paint₂ x y (!c)) k k := by
    refine ⟨fun i => ?_,fun _ => rfl,fun _ => rfl,fun i v => ?_,fun i v => ?_,fun i v => ?_⟩
    · simp [keep₂,keep,k,add_assoc,hit]
    · rw [keep₂,power_keep,power_keep]
      change _ + _ * bit (s.hit y i) = _
      unfold k; ring
    · rw [paint₂,power_paint,power_paint,hit_paint _ hne]
      unfold k; ring
    rw [paint₂,power_paint,power_paint,hit_paint _ hne]
    unfold k; ring
  have hd := s.dual q.z hne c
  have hw : Moves q s (s.keep₂ x y) (s.paint₂ x y c) (s.paint₂ x y (!c)) c k := by
    refine ⟨hd.stay,fun i => ?_,fun i => ?_,fun i hk => ?_⟩
    · by_cases hx : s.hit x i <;> by_cases hy : s.hit y i <;> norm_num [k,bit,hx,hy]
    · exact ((hd.response).rule i).elim (fun t => t.2.1)
        (fun t => by rw [t.2.1,t.2.2.1,add_zero])
    rw [hd.left,hd.right]
    by_cases hx : s.hit x i <;> by_cases hy : s.hit y i <;>
      norm_num [k,bit,hx,hy] at hk <;> norm_num [bit,hx,hy]
  have he : (∑ i, (s.side q.z c).w i * k i) =
      through (s.side q.z c) (s.hit x) + through (s.side q.z c) (s.hit y) := by
    simp [through,k,mul_add,sum_add_distrib]
  refine (drift h hm hw).trans (add_le_add le_rfl ?_)
  rw [he]
  refine (mul_le_mul_of_nonneg_left (add_le_add ha hb) (mul_pos q.price_pos q.positive).le).trans ?_
  linarith only [q.paid]

def legal (q : Rates) (s : Board V I) :=
  s.Sound q.n ∧ ∀ c, total (s.side q.z c) ≤ 2
abbrev Position (q : Rates) (V I : Type) [DecidableEq V] [Fintype I] := {s : Board V I // s.legal q}

theorem toll_nn (h : s.Sound q.n) (i : I) : 0 ≤ s.toll q i :=
  add_nonneg (add_nonneg (exp_pos _).le (exp_pos _).le) (mul_nonneg q.price_pos.le (h.second i))

theorem bill_nn (h : s.Sound q.n) (c : Bool) : 0 ≤ s.bill q c :=
  sum_nonneg fun i _ => mul_nonneg ((s.side q.z c).nn i) (toll_nn h _)

def penalty (q : Rates) (s : Board V I) :=
  ∑ i, ∑ j, (s.side q.z true).w i * (s.side q.z false).w j * bit (s.mark i j)

def node (q : Rates) (X : Position q V I) : Node I where
  pos := X.val.side q.z true
  neg := X.val.side q.z false
  extra := X.val.penalty q/(64*q.θ) + X.val.bill q true + X.val.bill q false
  nonneg := by
    apply add_nonneg _ (bill_nn X.property.1 false)
    apply add_nonneg _ (bill_nn X.property.1 true)
    exact div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg ((X.val.side q.z true).nn i)
        ((X.val.side q.z false).nn j)) (bit_nn _)) (mul_pos (by norm_num) q.positive).le
  bound := X.property.2 true
  bound' := X.property.2 false

theorem residue (X : Position q V I) :
    rest q.θ (node q X) X.val.mark = X.val.bill q true + X.val.bill q false := by
  unfold rest joint node penalty
  dsimp
  ring

end Board
end Barrier.Restrict
