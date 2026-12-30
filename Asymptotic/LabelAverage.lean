module
public import Asymptotic.Partners
public import Asymptotic.Window

@[expose] public section
noncomputable section
namespace ErdosAsymptotic
open Finset Grid Trial Late Distance Prefix

namespace Grid
variable {α β Ω : Type*} [Fintype α] [Fintype β] [Fintype Ω]

theorem swap_E (f : α → β → ℝ) :
    E (fun x => E (f x)) = E (fun y => E (fun x => f x y)) := by
  unfold E
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  ring

omit [Fintype α] in
theorem swap_avg (V : Finset α) (p : ℝ) (f : β → Finset α → ℝ) :
    E (fun x => avg p V (f x)) = avg p V (fun S => E (fun x => f x S)) := by
  unfold avg
  rw [E_sum V.powerset (fun x S => weight p V S * f x S)]
  simp_rw [E_left]

theorem restrict_E [DecidableEq α] [Nonempty Ω] (S : Finset α)
    (f : (S → Ω) → ℝ) :
    E f = E (fun a : α → Ω => f (fun x => a x.val)) := by
  rw [E_split (fun x => x ∈ S)]
  have h (x : S → Ω) (y : Outside S → Ω) :
      (fun p : S => (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S)
        (fun _ => Ω)).symm (x,y) p.val) = x := by
    funext p
    simp [Equiv.piEquivPiSubtypeProd,p.property]
  simp_rw [h,E_const]
  have fi {i j : Fintype (S → Ω)} (g : (S → Ω) → ℝ) : @E _ i g = @E _ j g := by
    cases Subsingleton.elim i j
    rfl
  exact fi f

/-- Symmetrize all three labels using one permutation after eliminating
adaptive selection. No assumption is made about the distribution of a
label chosen by the optimizer. -/
theorem rename_slots [DecidableEq β] (f : (β → Ω) → (Fin 3 → β) → ℝ) :
    (∑ X, E fun b => f b X) =
      E (fun b => ∑ X : Fin 3 → β, E (fun σ : Equiv.Perm β =>
        f (b ∘ σ.symm) (σ ∘ X))) := by
  rw [← E_sum univ f]
  have h (σ : Equiv.Perm β) :
      E (fun b => ∑ X, f (b ∘ σ.symm) (σ ∘ X)) = E (fun b => ∑ X, f b X) := by
    rw [← E_precomp σ (fun b => ∑ X, f b X)]
    exact congrArg E (funext fun b =>
      Equiv.sum_comp ((Equiv.refl (Fin 3)).arrowCongr σ) (f (b ∘ σ.symm)))
  have he (b : β → Ω) :
      (∑ X : Fin 3 → β, E (fun σ : Equiv.Perm β => f (b ∘ σ.symm) (σ ∘ X))) =
      E (fun σ : Equiv.Perm β => ∑ X, f (b ∘ σ.symm) (σ ∘ X)) :=
    (E_sum univ (fun (σ : Equiv.Perm β) X => f (b ∘ σ.symm) (σ ∘ X))).symm
  simp_rw [he]
  rw [swap_E (fun b (σ : Equiv.Perm β) => ∑ X, f (b ∘ σ.symm) (σ ∘ X))]
  simp_rw [h,E_const]

end Grid

/-- Per-mask majorant in raw count units. -/
def charge {α ι : Type*} [DecidableEq α] (I : Finset ι) (U : ι → Finset α)
    (k j H D B r : ℝ) (S : Finset α) :=
  8*B/k * gap I U k H r S + (j+4*D)*B/k^2 * omission I U H S +
    3*(1+2*D^2)*B * penalty I U (k^2) S

namespace Colour
variable {V : Type} [Fintype V] [DecidableEq V]
  {H : Finset (Finset V)} {B : Finset V} {w n s j step k : ℕ} {I : Bool}

theorem label_bound [NeZero w] (hw : w = s+j*step+step)
    (hu : Uniform k H) (hk : 2 ≤ k) (hb : B.card = k)
    (hj : 0 < j) (hc : 0 < cutoff s j step I)
    (X : Fin 3 → B) (hi : Function.Injective X)
    (S : Finset (Outside B)) (b : B → Fin n)
    {D Q P : ℝ} (hq : 0 < Q) (hcap : (k:ℝ) ≤ Q * P)
    (hδ : 1 - ((s-j*step:ℕ):ℝ)/w ≤ D/k)
    (hp : let c := ((cutoff s j step I):ℝ)
          Real.exp (-((w:ℝ)-c)/w * (k-1-(k:ℝ)/j)) * (1+2*k*((w:ℝ)-c)/c) ≤ P) :
    E (fun σ : Equiv.Perm B => E fun a : S → Fin w =>
      bit (ShortTriple H B (fun i => (σ (X i)).val) s j step I
        (stamped B (b ∘ σ.symm) S a))) ≤
    charge (partners H B) (tail B) k j Q D P (((s-j*step:ℕ):ℝ)/w) S := by
  have hc' : cutoff s j step I ≤ w := by unfold cutoff; split <;> omega
  have hd : s-j*step ≤ cutoff s j step I := by
    have := Nat.mul_le_mul_right step (Nat.sub_le j 1)
    unfold cutoff
    split <;> omega
  have ht := ordinary_triple (partners H B) (tail B) S (name B (X 0)) X hi hd hc hc'
    (k := k) (by rw [Fintype.card_coe,hb]) (by exact_mod_cast hk)
    (tail_width (by omega) hu) (Nat.cast_pos.mpr hj) hδ hq hcap hp
  simp_rw [restrict_E (Ω := Fin w) S]
  rw [swap_E]
  exact le_trans (joint_mono fun a σ => stamp_to_triple S (b ∘ σ.symm) a hw X σ) ht

/-- Failure witnessed at a fixed minimum and step. Only the combinatorial
number of allowed label triples is left in the inside expectation. -/
theorem step_bound {l : ℕ} [NeZero w] [NeZero l] (hw : w = s+j*step+step)
    (hn : n = w+l) (hu : Uniform k H) (hk : 2 ≤ k) (hb : B.card = k)
    (hj : 0 < j) (hc : 0 < cutoff s j step I)
    (A : (B → Fin n) → (Fin 3 → B) → Prop)
    (hi : ∀ b X, A b X → Function.Injective X)
    (sym : ∀ b X (σ : Equiv.Perm B), A (b ∘ σ.symm) (σ ∘ X) ↔ A b X)
    {D Q P : ℝ} (hq : 0 < Q) (hcap : (k:ℝ) ≤ Q * P)
    (hδ : 1 - ((s-j*step:ℕ):ℝ)/w ≤ D/k)
    (hp : let c := ((cutoff s j step I):ℝ)
          Real.exp (-((w:ℝ)-c)/w * (k-1-(k:ℝ)/j)) * (1+2*k*((w:ℝ)-c)/c) ≤ P) :
    E (fun r : V → Fin n => bit (∃ X : Fin 3 → B, A (fun x => r x.val) X ∧
      ∃ Y, Triple H B (tick ∘ r) s j step I (fun i => (X i).val) Y)) ≤
    (8 * 4800^3) * (E (fun b => ∑ X, bit (A b X)) *
      avg ((w:ℝ)/(w+l)) univ
        (charge (partners H B) (tail B) k j Q D P (((s-j*step:ℕ):ℝ)/w))) := by
  let p := (w:ℝ)/(w+l)
  let C := charge (partners H B) (tail B) k j Q D P (((s-j*step:ℕ):ℝ)/w)
  let F := fun b (X : Fin 3 → B) (S : Finset (Outside B)) => E fun a : S → Fin w =>
    bit (A b X ∧ ShortTriple H B (fun i => (X i).val) s j step I (stamped B b S a))
  let f := fun b X => avg p univ (F b X)
  have hw' := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos w)
  have hl' := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos l)
  have hlocal (b : B → Fin n) (X : Fin 3 → B) :
      E (fun σ : Equiv.Perm B => f (b ∘ σ.symm) (σ ∘ X)) ≤ bit (A b X) * avg p univ C := by
    unfold f
    rw [swap_avg univ p (fun σ : Equiv.Perm B => F (b ∘ σ.symm) (σ ∘ X)),← avg_scale]
    refine avg_mono (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith)) fun S _ => ?_
    unfold F
    by_cases ha : A b X
    · simp only [sym,ha,true_and,bit_pos trivial,one_mul]
      exact label_bound hw hu hk hb hj hc X (hi b X ha) S b hq hcap hδ hp
    · simp only [sym,ha,false_and,bit_neg (not_false),E_const,zero_mul,le_refl]
  let Q' (X : Fin 3 → B) (r : V → Fin n) :=
    A (fun x => r x.val) X ∧ ∃ Y, Triple H B (tick ∘ r) s j step I (fun i => (X i).val) Y
  refine le_trans (union_bound (Q := Q') (I := univ) ?_) ?_
  · rintro r ⟨X,h⟩
    exact ⟨X,mem_univ _,h⟩
  have bound (X : Fin 3 → B) : E (fun r => bit (Q' X r)) ≤ (8 * 4800^3) * E (fun b => f b X) :=
    triple_to_mask hw hn H B I (fun i => (X i).val) (fun b => A b X)
  refine le_trans (sum_le_sum fun X _ => bound X) ?_
  rw [← mul_sum,rename_slots f,← E_right]
  refine mul_le_mul_of_nonneg_left (E_mono fun b => ?_) (by norm_num)
  rw [sum_mul]
  exact sum_le_sum fun X _ => hlocal b X

end Colour
end ErdosAsymptotic
