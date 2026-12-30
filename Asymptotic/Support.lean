module
public import Asymptotic.Targets

@[expose] public section
namespace ErdosAsymptotic
open Finset

/-- Every vertex used by a finite family has a representative in its support.
Only a lower bound for obstructions on a finite palette needs to be proved. -/
theorem bound901_iff_finite (c : ℝ) (k : ℕ) :
    Bound901 c k ↔ ∀ {α : Type} [Fintype α] (H : Finset (Finset α)),
      Uniform k H → ¬ PropertyB H → c * scale k ≤ (H.card : ℝ) := by
  classical
  constructor
  · exact fun h _ _ H => h H
  intro h α H hu hb
  let V := H.biUnion id
  let lift (S : Finset α) := V.attach.filter (fun x => x.val ∈ S)
  have hs (S : Finset α) (hm : S ∈ H) : S ⊆ V :=
    fun _ hx => mem_biUnion.mpr ⟨S,hm,hx⟩
  have he (S : Finset α) (hm : S ∈ H) :
      (lift S).image Subtype.val = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hy).2
    · intro hx
      exact mem_image.mpr ⟨⟨x,hs S hm hx⟩,mem_filter.mpr ⟨mem_attach _ _,hx⟩,rfl⟩
  have hu' : Uniform k (H.image lift) := by
    intro T ht
    obtain ⟨S,hm,rfl⟩ := mem_image.mp ht
    rw [← card_image_of_injective _ Subtype.val_injective, he S hm, hu S hm]
  have hb' : ¬ PropertyB (H.image lift) := by
    rintro ⟨b,hb₀⟩
    apply hb
    refine ⟨fun x => if hx : x ∈ V then b ⟨x,hx⟩ else 0, ?_⟩
    intro S hm j
    obtain ⟨x,hx,hc⟩ := hb₀ (lift S) (mem_image_of_mem lift hm) j
    exact ⟨x.val,(mem_filter.mp hx).2,by simpa [x.property] using hc⟩
  exact (h (H.image lift) hu' hb').trans (Nat.cast_le.mpr card_image_le)

end ErdosAsymptotic
