import Literature
import IndependentSemanticAudit

namespace Literature
open Finset Filter

theorem split_iff {V : Type} (H : Finset (Finset V)) :
    Split H ↔ ErdosAsymptotic.PropertyB H := by
  classical
  constructor
  · rintro ⟨S,h⟩
    refine ⟨fun v => if v ∈ S then 0 else 1, fun E he i => ?_⟩
    obtain ⟨⟨x,hx,h⟩,y,hy,h'⟩ := h E he
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact ⟨x,hx,ite_eq_left h⟩
    exact ⟨y,hy,ite_eq_right h'⟩
  rintro ⟨b,h⟩
  refine ⟨{x | b x = 0}, fun E he => ?_⟩
  obtain ⟨x,hx,h₁⟩ := h E he 0
  obtain ⟨y,hy,h₂⟩ := h E he 1
  exact ⟨⟨x,hx,h₁⟩, y,hy,show b y ≠ 0 by omega⟩

theorem bicolour_iff {V : Type} (G : SimpleGraph V) :
    Bicolour G ↔ G.IsBipartite := by
  classical
  constructor
  · rintro ⟨S,h⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => if v ∈ S then 0 else 1) ?_⟩
    intro x y hxy
    by_cases hy : y ∈ S
    · simp [hy, show x ∉ S from fun hx => (h x y hxy).mp hx hy]
    simp [hy,(h x y hxy).mpr hy]
  rintro ⟨b⟩
  refine ⟨{x | b x = 0}, fun x y h => ?_⟩
  change b x = 0 ↔ b y ≠ 0
  have := b.valid h
  omega

theorem select_iff {V A : Type} (G : SimpleGraph V) (L : V → Finset A) :
    Select G L ↔ ErdosAsymptotic.ListColorable G L := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨SimpleGraph.Coloring.mk (fun v => (f v).val) (fun {x y} => h x y),
      fun v => (f v).property⟩
  rintro ⟨f,h⟩
  exact ⟨fun v => ⟨f v,h v⟩, fun _ _ hxy => f.valid hxy⟩

/-- Finite support preserves the exact obstruction cardinality, including n = 0. -/
theorem edge_exact (n : ℕ) : edgeCounts n = Barrier.badSizes n := by
  classical
  ext m
  constructor
  · rintro ⟨V,_,H,u,h,c⟩
    exact ⟨V,H,u,fun hp => h ((split_iff H).mpr hp),c⟩
  rintro ⟨V,H,u,h,rfl⟩
  let W := H.biUnion id
  let F (E : Finset V) := W.attach.filter (fun v => v.val ∈ E)
  have back (E) (he : E ∈ H) : (F E).image Subtype.val = E := by
    ext x
    constructor
    · intro hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hv).2
    intro hx
    have hw : x ∈ W := mem_biUnion.mpr ⟨E,he,hx⟩
    exact mem_image.mpr ⟨⟨x,hw⟩,mem_filter.mpr ⟨mem_attach _ _,hx⟩,rfl⟩
  refine ⟨↥W,inferInstance,H.image F,?_,?_,?_⟩
  · intro e he
    obtain ⟨E,hE,rfl⟩ := mem_image.mp he
    rw [← card_image_of_injective _ Subtype.val_injective,back E hE,u E hE]
  · rintro ⟨S,hS⟩
    apply h
    apply (split_iff H).mp
    refine ⟨Subtype.val '' S,fun E he => ?_⟩
    obtain ⟨⟨x,hx,xs⟩,y,hy,ys⟩ := hS (F E) (mem_image_of_mem F he)
    refine ⟨⟨x.val,(mem_filter.mp hx).2,x,xs,rfl⟩,y.val,(mem_filter.mp hy).2,?_⟩
    rintro ⟨z,hz,hzy⟩
    exact ys ((Subtype.ext hzy : z = y) ▸ hz)
  apply card_image_iff.mpr
  intro E he D hd eq
  exact (back E he).symm.trans ((congrArg (fun X : Finset ↥W => X.image Subtype.val) eq).trans (back D hd))

theorem order_exact (n : ℕ) : orders n = Barrier.badOrders n := by
  ext m
  constructor
  · rintro ⟨V,A,i,G,L,b,u,h,c⟩
    exact ⟨V,A,i,G,L,(bicolour_iff G).mp b,u,fun p => h ((select_iff G L).mpr p),c⟩
  rintro ⟨V,A,i,G,L,b,u,h,c⟩
  exact ⟨V,A,i,G,L,(bicolour_iff G).mpr b,u,fun p => h ((select_iff G L).mp p),c⟩

theorem attained (n : ℕ) : minimumEdges n ∈ edgeCounts n ∧ minimumOrder n ∈ orders n := by
  unfold minimumEdges minimumOrder
  rw [edge_exact, order_exact]
  exact ⟨Barrier.m_attained n, Barrier.order_attained n⟩

theorem from_flagship (h : Barrier.Diverges Barrier.m ∧ Barrier.Diverges Barrier.Nlist) :
    Strong ∧ EventuallyStrict ∧ Limits := by
  refine ⟨?_,?_,?_⟩
  · intro a ha
    obtain ⟨N,hN⟩ := Barrier.semantic901.mpr h.1 a ha
    obtain ⟨M,hM⟩ := Barrier.semantic629.mpr h.2 a ha
    refine ⟨max N M,fun n hn => ⟨?_,?_⟩⟩
    · intro V _ H u hs
      exact (split_iff H).mpr (hN n ((le_max_left _ _).trans hn) H u
        (by simpa [ErdosAsymptotic.scale,mul_assoc] using hs))
    intro V A _ G L b u hs
    exact (select_iff G L).mpr (hM n ((le_max_right _ _).trans hn) G L
      ((bicolour_iff G).mp b) u (by simpa [ErdosAsymptotic.scale,mul_assoc] using hs))
  · intro a ha
    obtain ⟨N,hN⟩ := (Barrier.divergence_iff _).mp h.1 a ha
    obtain ⟨M,hM⟩ := (Barrier.divergence_iff _).mp h.2 a ha
    filter_upwards [eventually_ge_atTop N,eventually_ge_atTop M] with n hn hm
    simpa [minimumEdges,minimumOrder,edge_exact,order_exact,Barrier.m,Barrier.Nlist,
      ErdosAsymptotic.scale,mul_assoc] using And.intro (hN n hn) (hM n hm)
  simpa only [Limits,minimumEdges,minimumOrder,edge_exact,order_exact,Barrier.Diverges,
    Barrier.m,Barrier.Nlist,ErdosAsymptotic.scale] using h

theorem review : Strong ∧ EventuallyStrict ∧ Limits := from_flagship Barrier.flagship
end Literature
#print axioms Literature.attained
#print axioms Literature.review
