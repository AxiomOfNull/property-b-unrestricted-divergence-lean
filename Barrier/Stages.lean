import Barrier.Alternative
import Barrier.Reindex
noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Arena
def family (rows : Bool → Finset I) (c : Bool) (j₀ : ℕ) := (rows (!c)) ×ˢ Icc 100 j₀

def schedule (S : Restrict.Board V I) (g lo hi : ℕ) (allow : I → I → Prop)
    (i : I × ℕ) : Stage V I where
  F := S.edge i.1
  j := i.2
  g := g
  stops := (Ico lo hi).image fun s => s + (i.2+1)*g
  start k := k - (i.2+1)*g
  allow := allow i.1

theorem aligned (S : Restrict.Board V I) (rows : Bool → Finset I) (c : Bool)
    {j₀ g lo hi L : ℕ} (allow : I → I → Prop) (h : hi+(j₀+1)*g ≤ L) :
    indexable (family rows c j₀) (schedule S g lo hi allow) L (j₀+1) g := by
  intro i hi'
  have hj := (mem_Icc.mp (mem_product.mp hi').2).2
  refine ⟨Nat.lt_succ_of_le hj,rfl,?_⟩
  intro k hk
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hk
  have hs' := (mem_Ico.mp hs).2
  have he : (i.2+1)*g ≤ (j₀+1)*g := Nat.mul_le_mul_right g (Nat.succ_le_succ hj)
  exact ⟨lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hs' he) h,by simp [schedule]⟩

theorem scheduled {D : ℕ} [NeZero D] {A : Arena V I} {S : Restrict.Board V I}
    {M : System V (Fin D) I} {c : Bool} {L j₀ lo : ℕ} {x : V → Fin D}
    {rows : Bool → Finset I} (allow : I → I → Prop)
    (he : A.edge = S.edge) (hr : A.rows = rows) (hm : M.edge = S.edge) (hm' : M.rows = rows c)
    (hp : A.time c = stamp M x) (hc : A.cut c ≤ L)
    (h : ∃ b ∈ A.rows (!c), ∃ s, lo < s ∧ s ≤ A.cut c ∧ A.startAt c s b ∧
      ∃ j, 100 ≤ j ∧ j ≤ j₀ ∧ A.Wins c b s j) :
    occurs M L (family rows c j₀) (schedule S A.step lo (A.cut c) allow) x := by
  obtain ⟨b,hb,s,hl,hu,ht,j,hj,hj',hw⟩ := h
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  refine ⟨(b,j),mem_product.mpr ⟨hr ▸ hb,mem_Icc.mpr ⟨hj,hj'⟩⟩,
    t+(j+1)*A.step,mem_image.mpr ⟨t,mem_Ico.mpr ⟨by omega,by omega⟩,rfl⟩,?_⟩
  unfold Stage.hit
  simp only [schedule,Nat.add_sub_cancel]
  refine ⟨A,c,b,he.trans hm.symm,hp,(congrFun hr _).trans hm'.symm,congrFun he _,rfl,hc,?_,hw⟩
  unfold startAt at ht
  rw [he,hp] at ht
  exact ht

end Barrier.Factory
