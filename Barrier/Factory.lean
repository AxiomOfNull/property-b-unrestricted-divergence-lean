import Barrier.Reseed

noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]

def size (n k : ℕ) := 100*k*n
def base (n k U : ℕ) (a : ℕ) := 50*k*n - 100*k*U*a
def speed (F : Finset V) (R : ℕ) (v : V) := if v ∈ F then 1 else R
def cut (k U : ℕ) := 100*k*U
def span (k U T : ℕ) := 100*k*(U+T)
def off (n k : ℕ) := 47*k*n

def run (n k U R : ℕ) (S : Restrict.Board V I) (rows : Finset I) (last limit : ℕ) :
    System V (Fin (size n k)) I :=
  ⟨rows,S.edge,fun v => tick (base n k U (speed S.fresh R v)) (speed S.fresh R v),
    S.fresh,last,limit⟩

structure Fits (n k U T R : ℕ) : Prop where
  pos : 0 < n
  fine : 0 < k
  nonzero : 0 < R
  left : 100*U*R ≤ n
  right : 100*T*R ≤ n

variable {n k U T R : ℕ} [NeZero (size n k)] (S : Restrict.Board V I)
    (rows : Finset I) (last limit : ℕ)

theorem Fits.lower (h : Fits n k U T R) {a : ℕ} (ha : a ≤ R) :
    49*k*n ≤ base n k U a ∧ base n k U a + 100*k*U*a = 50*k*n := by
  have hv : 100*k*U*a ≤ k*n := by
    rw [show 100*k*U*a = k*(100*U*a) by ring]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ ha).trans h.left)
  unfold base
  rw [show 50*k*n = 50*(k*n) by ring,show 49*k*n = 49*(k*n) by ring]
  omega

theorem Fits.upper (h : Fits n k U T R) {a : ℕ} (ha : a ≤ R) :
    base n k U a+a*span k U T ≤ 51*k*n := by
  have hv : 100*k*T*a ≤ k*n := by
    rw [show 100*k*T*a = k*(100*T*a) by ring]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ ha).trans h.right)
  rw [show a*span k U T = 100*k*U*a+100*k*T*a by unfold span;ring,
    ← add_assoc,(h.lower ha).2,show 50*k*n = 50*(k*n) by ring,show 51*k*n = 51*(k*n) by ring]
  omega

theorem speed_le (F : Finset V) (h : 0 < R) (v : V) : speed F R v ≤ R := by
  unfold speed;split <;> omega

theorem speed_pos (F : Finset V) (h : 0 < R) (v : V) : 0 < speed F R v := by
  unfold speed;split <;> omega

theorem interior (h : Fits n k U T R) :
    Interior (run n k U R S rows last limit) (fun v => base n k U (speed S.fresh R v))
      (speed S.fresh R) (off n k) (span k U T) := by
  refine ⟨fun _ => rfl,speed_pos _ h.nonzero,fun v hv => if_pos hv,fun v => ?_,fun v => ?_⟩
  · unfold off size
    nlinarith only [(h.lower (speed_le S.fresh h.nonzero v)).1,Nat.zero_le (k*n)]
  unfold off size
  nlinarith only [h.upper (speed_le S.fresh h.nonzero v),Nat.zero_le (k*n)]

theorem window (h : Fits n k U T R) :
    Window (run n k U R S rows last limit) (fun v => base n k U (speed S.fresh R v))
      (speed S.fresh R) 0 (span k U T) := by
  refine ⟨fun _ => rfl,speed_pos _ h.nonzero,fun v hv => if_pos hv,fun v => ?_,fun v => ?_⟩
  · unfold size
    nlinarith only [(h.lower (speed_le S.fresh h.nonzero v)).1,Nat.zero_le (k*n)]
  unfold size
  nlinarith only [h.upper (speed_le S.fresh h.nonzero v),Nat.zero_le (k*n)]

end Barrier.Factory
