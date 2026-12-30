import Barrier.Mixture
import Barrier.Profile
noncomputable section
namespace Barrier.Rows
open Finset ErdosAsymptotic.Grid
open scoped Classical
variable {V R ι : Type} [Fintype V] [DecidableEq V] {D : ℕ} [NeZero D]
    (M : System V (Fin D) R) (F : Finset V)

open Triples Plant
variable {r b : V → ℕ} {n Q H e : ℝ} {L : ℕ} {hn : 0 < velocity r F}

open ErdosAsymptotic.Colour
variable {s t u j : ℕ}

open Sign Clock

def adjust (fresh : Finset V) (b : V → ℕ) (m : ℕ) (v : V) (z : Bool) :=
  if v ∈ fresh then (if z then b v + m else b v - m) else b v

def reseed (b r : V → ℕ) (m : ℕ) (z : V → Bool) : System V (Fin D) R :=
  { M with time := fun v => tick (adjust M.fresh b m v (z v)) (r v) }

structure Interior (b r : V → ℕ) (m L : ℕ) : Prop where
  law : ∀ v, M.time v = tick (b v) (r v)
  speed : ∀ v, 0 < r v
  fresh : ∀ v ∈ M.fresh, r v = 1
  lo : ∀ v, D+100*m ≤ 100*b v
  hi : ∀ v, 100*(b v+r v*L+m) ≤ 99*D

variable {m : ℕ}
theorem Interior.band (h : Interior M b r m L) : Band M b r L :=
  ⟨h.law,h.speed,fun v => by have := h.lo v;omega,fun v => by have := h.hi v;omega⟩

theorem Interior.adjust_band (h : Interior M b r m L) (z : V → Bool) :
    Band (reseed M b r m z) (fun v => adjust M.fresh b m v (z v)) r L := by
  refine ⟨fun _ => rfl,h.speed,fun v => ?_,fun v => ?_⟩
  · have := h.lo v;unfold adjust;split_ifs <;> omega
  have := h.hi v;unfold adjust;split_ifs <;> omega

theorem Interior.profile (h : Interior M b r m L) {x : ℝ}
    (hx : Profile M r 0 x (fun _ => false)) (z : V → Bool) :
    Profile (reseed M b r m z) r (2*(m:ℝ)/D) x z := by
  intro v
  have ha := h.lo v
  have hb := h.hi v
  have he := hx v
  simp only [prefixProb,h.law,Clock.cdf (h.speed v),Nat.mul_zero,Nat.add_zero,
    min_eq_left (by omega : b v ≤ D),ite_self,zero_mul,add_zero] at he
  have hw : adjust M.fresh b m v (z v) ≤ D := by unfold adjust;split_ifs <;> omega
  change 2*pr (fun u : Fin D => tick (adjust M.fresh b m v (z v)) (r v) u ≤ 0) =
    1+(if v ∈ M.fresh then 2*(m:ℝ)/D else 0)*sign (z v)+x*(r v:ℝ)
  rw [Clock.cdf (h.speed v),Nat.mul_zero,Nat.add_zero,min_eq_left hw]
  by_cases hv : v ∈ M.fresh
  · cases hz : z v <;>
      simp [adjust,hv,hz,sign,Nat.cast_sub (by omega : m ≤ b v),sub_div,add_div] <;> simp only [div_eq_mul_inv] at he ⊢ <;> linarith only [he]
  simp [adjust,hv,he]

theorem Interior.mix (h : Interior M b r m L) (P : (V → Fin (L+2)) → Prop) :
    pr (fun x => P (readout L M.time x)) =
      E (fun z => pr (fun x => P (readout L (reseed M b r m z).time x))) := by
  refine mixture L M.time
    (fun v z => @tick D (adjust M.fresh b m v z) (r v)) ?_ P
  intro v k hk
  have ha := h.lo v
  have hb : 100*(b v+r v*k+m) ≤ 99*D := le_trans (by gcongr) (h.hi v)
  have hw (z) : adjust M.fresh b m v z + r v*k ≤ D := by unfold adjust;split_ifs <;> omega
  simp only [E,Fintype.sum_bool,Fintype.card_bool,Nat.cast_ofNat,h.law,Clock.cdf (h.speed v),
    min_eq_left (hw _),min_eq_left (by omega : b v+r v*k ≤ D)]
  by_cases hv : v ∈ M.fresh <;>
    simp [adjust,hv,Nat.cast_sub (by omega : m ≤ b v),add_div,sub_div] <;> ring

end Barrier.Rows
