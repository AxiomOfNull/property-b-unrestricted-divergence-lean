import Barrier.Factory

noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]

variable {n k U T R : ℕ} [NeZero (size n k)] (S : Restrict.Board V I)
    (rows : Finset I) (last limit : ℕ)

theorem profile (h : Fits n k U T R) :
    Profile (run n k U R S rows last limit) (speed S.fresh R)
      0 (-2*(U:ℝ)/n) (fun _ => false) := by
  intro v
  let a := speed S.fresh R v
  have hk : (0:ℝ) < k := by exact_mod_cast h.fine
  have hn : (0:ℝ) < n := by exact_mod_cast h.pos
  have he := (h.lower (speed_le S.fresh h.nonzero v)).2
  have he' : base n k U a ≤ size n k := by
    have h₀ : base n k U a + 100*k*U*a = 50*k*n := he
    unfold size;nlinarith only [h₀,Nat.zero_le (100*k*U*a),Nat.zero_le (k*n)]
  have hh : (base n k U a:ℝ) + 100*k*U*(a:ℝ) = 50*k*n := by exact_mod_cast he
  change 2*pr (fun y : Fin (size n k) => tick (base n k U a) a y ≤ 0) =
    1+(if v ∈ S.fresh then (0:ℝ) else 0)*Sign.sign false+(-2*(U:ℝ)/n)*a
  rw [cdf (speed_pos S.fresh h.nonzero v),Nat.mul_zero,Nat.add_zero,min_eq_left he']
  simp only [ite_self,zero_mul,add_zero,size,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  linarith only [hh]

theorem mesh_fine (h : Fits n k U T R)
    (hd : 2*(∑ v, speed S.fresh R v) ≤ k) :
    200*(∑ v, (speed S.fresh R v:ℝ)) ≤ size n k := by
  have hn : 100*k ≤ size n k := Nat.le_mul_of_pos_right _ h.pos
  norm_cast
  omega

theorem normalized (h : Fits n k U T R) :
    2*(off n k:ℝ)/size n k = 47/50 := by
  have hk : (0:ℝ) < k := by exact_mod_cast h.fine
  have hn : (0:ℝ) < n := by exact_mod_cast h.pos
  unfold off size
  push_cast;field_simp;ring

theorem velocity_eq {q : Restrict.Rates} (hs : S.Sound q.n)
    (hr : q.R = (R:ℝ)) (i : I) :
    velocity (speed S.fresh R) (S.edge i) = S.width q i := by
  rw [Restrict.Board.width_eq hs,hr,velocity]
  exact sum_congr rfl fun v _ => by simp [speed,apply_ite Nat.cast]

theorem arbitrarily_fine (n R K : ℕ) (hn : 0 < n) :
    ∃ k : ℕ, 0 < k ∧ NeZero (size n k) ∧ K ≤ k ∧ 2*(∑ v, speed S.fresh R v) ≤ k := by
  refine ⟨2*(∑ v, speed S.fresh R v)+K+1,by omega,⟨?_⟩,by omega,by omega⟩
  unfold size;positivity

end Barrier.Factory
