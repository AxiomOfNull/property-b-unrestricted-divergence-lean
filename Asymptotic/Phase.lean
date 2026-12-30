module
public import Asymptotic.Charges
public import Asymptotic.Stop
public import Asymptotic.Group

@[expose] public section
noncomputable section
namespace ErdosAsymptotic.Colour
open Finset Trial Grid Late Prefix

variable {V β : Type} [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β]
  {H : Finset (Finset V)} {B : Finset V} {s j step N k : ℕ} {I : Bool}

/-- Only information about ranks on B remains in the admissible slot set. -/
def allowed (s j step : ℕ) (I : Bool) (b : β → Fin N) (X : Fin 3 → β) : Prop :=
  Function.Injective X ∧ (∀ i, tick (b (X i)) ≤ s+j*step) ∧
    (∃ x, firstAt x s b) ∧
    (I = true → j = 10 ∨ (band s (s+(j-1)*step) b).card ≤ j)

theorem first_symm (b : β → Fin N) (σ : Equiv.Perm β) :
    (∃ x, firstAt x s (b ∘ σ.symm)) ↔ ∃ x, firstAt x s b := by
  constructor
  · rintro ⟨x,hx,he⟩
    refine ⟨σ.symm x,hx,fun y hy => ?_⟩
    have hne : σ y ≠ x := fun h => (mem_erase.mp hy).1 (σ.eq_symm_apply.mpr h)
    simpa using he (σ y) (mem_erase.mpr ⟨hne,mem_univ _⟩)
  · rintro ⟨x,hx,he⟩
    refine ⟨σ x,by simpa using hx,fun y hy => ?_⟩
    exact he (σ.symm y) (mem_erase.mpr ⟨fun h =>
      (mem_erase.mp hy).1 (σ.symm_apply_eq.mp h),mem_univ _⟩)

theorem allowed_symm (b : β → Fin N) (X : Fin 3 → β) (σ : Equiv.Perm β) :
    allowed s j step I (b ∘ σ.symm) (σ ∘ X) ↔ allowed s j step I b X := by
  have he (p) : band s p (b ∘ σ.symm) = (band s p b).image σ := by
    ext z
    simp [band,← σ.eq_symm_apply]
  have hi : Function.Injective (σ ∘ X) ↔ Function.Injective X :=
    ⟨fun h i l hl => h (congrArg σ hl),fun h => σ.injective.comp h⟩
  simp only [allowed,hi,he,card_image_of_injective _ σ.injective,first_symm,
    Function.comp_apply,Equiv.symm_apply_apply]

def phase (H : Finset (Finset V)) (B : Finset V) (s j step : ℕ) (I : Bool)
    (r : V → Fin N) : Prop :=
  ∃ X : Fin 3 → B, allowed s j step I (fun x => r x.val) X ∧
    ∃ Y, Triple H B (tick ∘ r) s j step I (fun i => (X i).val) Y

/-- Move from the concrete stopping rule to a union over fixed minima,
steps and cases. No ordering of the other ranks is required. -/
theorem phase_of_stop {r : V → Fin N} (inj : Function.Injective (tick ∘ r))
    {x : V} (hx : x ∈ B) (hmin : ∀ y ∈ B, tick (r x) ≤ tick (r y))
    {L Y : Fin 3 → V}
    (h : Triple H B (tick ∘ r) (tick (r x)) j step I L Y)
    (hcase : I = true → j = 10 ∨
      (group B (tick ∘ r) (tick (r x)+(j-1)*step)).card < j-1) :
    phase H B (tick (r x)) j step I r := by
  let X : Fin 3 → B := fun i => ⟨L i,(mem_filter.mp (h.members i)).1⟩
  refine ⟨X,⟨fun _ _ he => h.labels (congrArg Subtype.val he),
    fun i => (mem_filter.mp (h.members i)).2,⟨⟨x,hx⟩,rfl,?_⟩,?_⟩,Y,h⟩
  · intro y hy
    refine lt_of_le_of_ne (hmin y y.property) ?_
    intro he
    exact (mem_erase.mp hy).1 (Subtype.ext (inj he.symm))
  intro hI
  rcases hcase hI with h₁|h₁
  · exact Or.inl h₁
  right
  let b := fun y : B => r y.val
  let p := tick (r x)+(j-1)*step
  have hs : (band (tick (r x)) p b).image Subtype.val ⊆ group B (tick ∘ r) p := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨z.property,(mem_filter.mp hz).2.2⟩
  rw [← card_image_of_injective _ Subtype.val_injective]
  exact (card_le_card hs).trans (h₁.le.trans (Nat.sub_le _ _))

def choices (B : Finset V) (N s j step : ℕ) (I : Bool) :=
  E fun b : B → Fin N => ∑ X, bit (allowed s j step I b X)

def height (j : ℕ) (I : Bool) : ℝ := if I then 0 else (j:ℝ)-1

def factor (j : ℕ) (I : Bool) : ℝ :=
  Real.exp (30-2*((j:ℝ)+1)-2*height j I) * (1+24*(j:ℝ))

def threshold (k j : ℕ) : ℝ := k * Real.exp (4*((j:ℝ)+1))

theorem phase_estimate (hu : Uniform k H) (hk : 2 ≤ k) (hb : B.card = k)
    (hj : 1 ≤ j) (hjk : j ≤ k) (hn : N = k*step) (hs : 0 < step)
    (hlo : (N:ℝ)/4 ≤ (s:ℝ)-j*step) (hw : s+j*step+step < N)
    (hwin : (s:ℝ)+j*step+step ≤ N*(1/2+1/(j:ℝ))) (I : Bool) :
    let w := s+j*step+step
    E (fun r : V → Fin N => bit (phase H B s j step I r)) ≤
      (8 * 4800^3) * (choices B N s j step I *
        avg ((w:ℝ)/N) univ (charge (partners H B) (tail B)
          k j (threshold k j) (12*j) (factor j I) (((s-j*step:ℕ):ℝ)/w))) := by
  intro w
  let l := N-w
  have nw : 0 < w := by unfold w; omega
  have nl : 0 < l := by unfold l w; omega
  have nz : NeZero w := ⟨nw.ne'⟩
  have nz' : NeZero l := ⟨nl.ne'⟩
  have he : N = w+l := by unfold l w; omega
  have hcN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsub : j*step ≤ s := by exact_mod_cast (show (j:ℝ)*step ≤ s by linarith)
  have hcut : ((cutoff s j step I):ℝ) = (s:ℝ) - height j I * step := by
    have hp := (Nat.mul_le_mul_right step (Nat.sub_le j 1)).trans hsub
    cases I <;> simp [cutoff,height,Nat.cast_sub hp,Nat.cast_sub hj]
  have h₁ : 0 ≤ height j I := by
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
    cases I <;> simp [height]
    linarith
  have h₂ : height j I ≤ (j:ℝ) := by cases I <;> simp [height]
  have h₃ : (N:ℝ)/4 ≤ (cutoff s j step I:ℝ) := by
    rw [hcut]
    linarith [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) step)]
  have hw' : (w:ℝ) = s+(j:ℝ)*step+step := by simp [w]
  have hsk : (N:ℝ) = (k:ℝ)*step := by exact_mod_cast hn
  have ht := Window.marks (k := k) (A := (j:ℝ)+1) (j := j) (w := w)
    (c := (cutoff s j step I:ℝ)) (d := ((s-j*step:ℕ):ℝ)) rfl
    (by exact_mod_cast hj) (by exact_mod_cast hjk) h₁ h₂ hcN h₃
    (by rw [hw',hcut]; nlinarith [Nat.cast_nonneg (α := ℝ) step])
    (by exact_mod_cast hw.le) (by positivity)
    (by exact_mod_cast (show s-j*step ≤ w by unfold w; omega))
    (hw'.le.trans hwin)
    (by rw [hw',hcut,hsk]; ring)
    (by rw [hw',Nat.cast_sub hsub,Nat.cast_mul,hsk]
        have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
        nlinarith [mul_le_mul_of_nonneg_right hj'
          (by positivity : 0 ≤ (k:ℝ)*step)])
  have h := step_bound (w := w) (I := I) rfl he hu hk hb hj
    (Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity) h₃))
    (allowed s j step I) (fun _ _ ha => ha.1) (fun _ _ _ => allowed_symm _ _ _)
    (show 0 < threshold k j from mul_pos (Nat.cast_pos.mpr (by omega)) (Real.exp_pos _))
    ht.2.2 ht.2.1 ht.1
  have he' : (N:ℝ) = (w:ℝ)+l := by exact_mod_cast he
  rw [← he'] at h
  exact h

end ErdosAsymptotic.Colour
