import Barrier.Window
import Barrier.Clock
noncomputable section
namespace Barrier.Rows
open Finset ErdosAsymptotic.Grid
open scoped Classical
variable {V R ι : Type} [Fintype V] [DecidableEq V] {D : ℕ} [NeZero D]
    (M : System V (Fin D) R) (F : Finset V)

def stamp (x : V → Fin D) (v : V) := M.time v (x v)

/-- A single tail with a specified strict maximum and its other
coordinates bounded by the supplied cutoff. -/
def Peak (d h : ℕ) (a v : V) (x : V → Fin D) :=
  d < stamp M x v ∧ v ∉ F ∧
  ∃ i ∈ M.rows, contact M F a i ∧ v ∈ M.edge i ∧
    ∀ z ∈ M.edge i, z ∉ F → z ≠ v → stamp M x z < stamp M x v ∧ stamp M x z ≤ h

def TicketAt (d h u g : ℕ) (a v : V) (x : V → Fin D) :=
  Peak M F d h a v x ∧ (u < stamp M x v →
    ∃ W : Finset V, v ∈ W ∧ ∀ z ∈ W, u < stamp M x z ∧
      Peak M F d h a z x ∧ stamp M x z ≤ u + g*(160*W.card))

theorem samePast {x y : V → Fin D} {u : ℕ} (hy : box (fiber M F u x) y) :
    box (fiber M F u y) x := fun v hv => (hy v hv).symm

theorem past_stamp {x y : V → Fin D} {u : ℕ} (hy : box (fiber M F u x) y)
    {v : V} (hv : v ∉ F) :
    min (stamp M y v) (u+1) = min (stamp M x v) (u+1) := hy v hv

theorem fixed_stamp {x y : V → Fin D} {u : ℕ} (hy : box (fiber M F u x) y)
    {v : V} (hv : v ∉ F) (ht : stamp M x v ≤ u) :
    stamp M y v = stamp M x v := by have := past_stamp M F hy hv; omega

theorem fixed_peak {x y : V → Fin D} {d h u : ℕ} {a v : V} (hy : box (fiber M F u x) y)
    (hp : Peak M F d h a v x) (ht : stamp M x v ≤ u) :
    Peak M F d h a v y ∧ stamp M y v ≤ u := by
  obtain ⟨hd,hv,i,hi,hc,hm,h⟩ := hp
  have he := fixed_stamp M F hy hv ht
  refine ⟨⟨by omega,hv,i,hi,hc,hm,fun z hz ho hn => ?_⟩,by omega⟩
  obtain ⟨hh,hb⟩ := h z hz ho hn
  rw [fixed_stamp M F hy ho (by omega),he]
  exact ⟨hh,hb⟩

def options (h u : ℕ) (a : V) (x : V → Fin D) :=
  univ.filter fun v => v ∉ F ∧ u < stamp M x v ∧
    ∃ i ∈ M.rows, contact M F a i ∧ v ∈ M.edge i ∧
      ∀ z ∈ M.edge i, z ∉ F → z ≠ v → stamp M x z ≤ h

theorem predict {x y : V → Fin D} {d h u : ℕ} {a v : V} (hh : h ≤ u)
    (hy : box (fiber M F u x) y) (hp : Peak M F d h a v x) (ht : u < stamp M x v) :
    v ∈ options M F h u a y := by
  obtain ⟨_,hv,i,hi,hc,hm,h⟩ := hp
  have := past_stamp M F hy hv
  refine mem_filter.mpr ⟨mem_univ _,hv,by omega,i,hi,hc,hm,fun z hz ho hn => ?_⟩
  have hb := (h z hz ho hn).2
  rw [fixed_stamp M F hy ho (by omega)]
  exact hb

theorem hit_option {x y : V → Fin D} {d h u : ℕ} {a v : V} (hd : d ≤ u) (hh : h ≤ u)
    (hy : box (fiber M F u x) y) (hp : v ∈ options M F h u a x) :
    Peak M F d h a v y ∧ u < stamp M y v := by
  obtain ⟨hv,ht,i,hi,hc,hm,h⟩ := (mem_filter.mp hp).2
  have := past_stamp M F hy hv
  refine ⟨⟨by omega,hv,i,hi,hc,hm,fun z hz ho hn => ?_⟩,by omega⟩
  have hb := h z hz ho hn
  rw [fixed_stamp M F hy ho (by omega)]
  exact ⟨by omega,hb⟩

theorem option_fee {h u : ℕ} (a : V) (x : V → Fin D) (hh : h ≤ u) (w : ℕ) :
    price (fiber M F u x) (options M F h u a x) (fun v z => M.time v z ≤ w) ≤ fee M F u w x a := by
  unfold fee price
  split
  · exact min_le_left _ _
  apply min_le_min_left
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (prob_bounds _ _ _).1)
  intro v hv
  obtain ⟨hn,ht,i,hi,hc,hm,h⟩ := (mem_filter.mp hv).2
  exact mem_filter.mpr ⟨mem_univ _,hn,ht,i,hi,hc,hm,fun z hz ho hd => (h z hz ho hd).trans hh⟩

theorem paid_early {d h u : ℕ} {a v : V} (x : V → Fin D) (w : ℕ)
    (hp : Peak M F d h a v x) (ht : stamp M x v ≤ u) :
    fee M F u w x a = 1 := by
  obtain ⟨_,_,i,hi,hc,hm,h⟩ := hp
  have hr : tailReady M F u a x := by
    refine ⟨i,hi,hc,fun z hz ho => ?_⟩
    by_cases hz' : z = v
    · subst z;exact ht
    exact ((h z hz ho hz').1.le.trans ht)
  rw [fee,ite_eq_left hr]

theorem fee_nn (u w : ℕ) (x : V → Fin D) (a : V) : 0 ≤ fee M F u w x a := by
  unfold fee
  split
  · exact zero_le_one
  exact le_min zero_le_one (sum_nonneg fun z _ => (prob_bounds _ _ _).1)

end Barrier.Rows
