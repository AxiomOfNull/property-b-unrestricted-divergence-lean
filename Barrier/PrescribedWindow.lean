import Barrier.GatherCosts

noncomputable section
namespace Barrier.Close
open Rows Factory Finset ErdosAsymptotic.Grid Real Restrict ShortCut Arena
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
    {S : Board V I} {q : Rates} {rows : Bool → Finset I} {c : Bool}
    {n k U T R t u w j s J l : ℕ} [NeZero (size n k)] {A η X B g : ℝ}

def eligible (s j d : ℕ) (f : Bool) := f = true ∨ (j-1)*d ≤ s+1

/-- A candidate for the early-maximum branch must have positive rank.
This excludes truncation of its lower cutoff at the zero atom. -/
theorem capture {D : ℕ} [NeZero D] {M : System V (Fin D) I} {G : Arena V I}
    {x : V → Fin D} {i : I} {r : V → ℕ}
    (hp : G.Prescribed c i (s+1) j) (he : M.edge = G.edge)
    (ht : stamp M x = G.time c) (hr : G.rows c ⊆ M.rows)
    (hm : minAt M (G.edge i) (s+1) x) (hj : 100 < j) :
    ∃ f, eligible s j G.step f ∧
      (prescribedFrame s j G.step f).event M (G.edge i) r x := by
  by_cases hh : (j-1)*G.step ≤ s+1
  · obtain ⟨f,hf⟩ := prescribed_region (r:=r) hp he ht hr hm hj
    exact ⟨f,Or.inr hh,hf⟩
  obtain ⟨a,v,ha,hv,h₀,htest⟩ := hp
  have ha' (b) : a b ∈ G.edge i ∧ stamp M x (a b) ≤ s+1+j*G.step := by
    rw [ht];exact mem_filter.mp (h₀ b).1
  have hx := caught_of_min hm (a:=a) (fun b => (ha' b).2)
  have hh' := (h₀ 0).2.1
  rcases htest with ⟨hl,hz⟩|hl
  · refine ⟨true,Or.inl rfl,a,ha,fun b => (ha' b).1,⟨hm,?_,hx.2.2⟩,v,hv,fun b =>
      (h₀ b).clock he ht (fun i hi _ => hr hi) ?_⟩
    · rw [ht];exact (hl.resolve_left hj.ne').le
    left
    simp only [Rows.Frame.l,prescribedFrame,ordinary,ite_true]
    split
    · subst b;exact hz.le
    exact (mem_filter.mp (h₀ b).1).2
  omega

def windows (l j d : ℕ) (f : Bool) :=
  ((range l).filter fun s => f = true ∨ (j-1)*d ≤ s+1).image (fun s => s+(j+1)*d)
def slot (j d : ℕ) (f : Bool) (a : ℕ) := prescribedFrame (a-(j+1)*d) j d f
def laps (j : ℕ) (f : Bool) := if f then j else 2*j
def charge (j : ℕ) (f : Bool) := concession (laps j f)

theorem wide_one (j : ℕ) : 1 ≤ wide j := by
  unfold wide;linarith [Nat.cast_nonneg (α:=ℝ) j]

theorem setup {f : Bool} {a : ℕ} (h : Fits n k U T R)
    (hl : l+(j+1)*(100*k) ≤ span k U T) (ha : a ∈ windows l j (100*k) f) (hj : 100 < j) :
    let z := slot j (100*k) f a
    z.Valid (span k U T) ∧ z.w = a+1 ∧
    100*width z.d z.w*(n/2:ℝ) ≤ wide j * size n k ∧
    laps j f*(100*k) ≤ z.w-z.c := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
  obtain ⟨hs',hf⟩ := mem_filter.mp hs
  have hm : s ∈ Ico 0 l := mem_Ico.mpr ⟨Nat.zero_le _,mem_range.mp hs'⟩
  have hb := horizon (lo:=0) h (le_refl j) hl
  have hmem := mem_image_of_mem (fun t => t+(j+1)*(100*k)) hm
  have h₁ := hb.valid _ hmem
  have h₂ := hb.clock _ hmem
  have h₃ := hb.speed _ hmem
  simp only [Nat.add_sub_cancel] at h₁ h₂ h₃
  have h₄ : height j ≤ wide j := by unfold height wide;linarith [Nat.cast_nonneg (α:=ℝ) j]
  simp only [slot,Nat.add_sub_cancel]
  refine ⟨⟨h₁.1,h₁.2.1,?_,?_,by simp [prescribedFrame,ordinary]⟩,
    h₂,?_,?_⟩
  · have := Nat.mul_le_mul_right (100*k) (show j-1 ≤ j by omega)
    cases f <;> simp [prescribedFrame,ordinary] <;> omega
  · cases f <;> simp [prescribedFrame,ordinary] <;> omega
  · change 100*width _ (ordinary s j (100*k)).w*_ ≤ _
    rw [h₂]
    exact h₃.trans (mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg _))
  have h₅ : (j-1)*(100*k)+100*k = j*(100*k) := by
    rw [← Nat.succ_mul,show (j-1).succ = j by omega]
  cases f <;> simp [laps,Rows.Frame.w,prescribedFrame,ordinary,Nat.mul_assoc] at * <;> omega

end Barrier.Close
