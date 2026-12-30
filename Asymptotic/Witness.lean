module
public import Asymptotic.Exposure
public import Asymptotic.Exchange

@[expose] public section
noncomputable section
namespace ErdosAsymptotic.Late
open Finset Exchange
variable {α ι X R : Type*} [Fintype α] [DecidableEq α] [Fintype X]

/-- The early sets can encode a different cutoff for the first slot.
The only input about a live point is its identity. -/
def candidates (T : ι → Finset (Finset α)) (early : ι → Finset α) (v : X → α)
    (i : ι) : Finset X :=
  univ.filter fun x => ∃ S ∈ T i, v x ∈ S ∧ S.erase (v x) ⊆ early i

/-- Turning an optimal assignment into adaptive late sets. R indexes the
active rows, X the still unexposed points. All late completions at a label
are counted, even those outside the three originally selected rows. -/
theorem adaptive_of_optimal {ok : R → α → Prop} {step u m : ℕ}
    {time cost : α → ℕ} {finish : R → ℕ} {f : R → α}
    (opt : Optimal ok (priceAt step time finish) cost f)
    (last : R → α) (eligible : ∀ r, ok r (last r))
    (ends : ∀ r, time (last r) = finish r)
    (label : ι → α) (past : ∀ i, time (label i) ≤ u)
    (T : ι → Finset (Finset α)) (early : ι → Finset α)
    (v : X ↪ α) (z : X → Fin m) (clock : ∀ x, time (v x) = u + tick (z x))
    (outs : ∀ i r, f r = label i → u < finish r → ∃ x, v x = last r)
    (tails : ∀ i r, f r = label i → u < finish r →
      ∃ S ∈ T i, last r ∈ S ∧ S.erase (last r) ⊆ early i)
    (pick : ι → R) (hp : ∀ i, f (pick i) = label i)
    (late : ∀ i, u < finish (pick i)) (inj : Function.Injective fun i => last (pick i)) :
    Adaptive (candidates T early v) tick step z := by
  classical
  let D (i : ι) := univ.filter fun x : X =>
    ∃ r, f r = label i ∧ u < finish r ∧ v x = last r
  have hd (i : ι) (x : X) : x ∈ D i ↔ ∃ r, f r = label i ∧ u < finish r ∧ v x = last r := by
    simp [D]
  choose rep hr using fun i => outs i (pick i) (hp i) (late i)
  refine ⟨D,rep,?_,?_,fun i => (hd i _).mpr ⟨pick i,hp i,late i,hr i⟩,?_⟩
  · intro i x hx
    obtain ⟨r,hf,hl,hx'⟩ := (hd i x).mp hx
    apply mem_filter.mpr
    rw [hx']
    exact ⟨mem_univ _,tails i r hf hl⟩
  · intro i j he
    exact inj ((hr i).symm.trans ((congrArg v he).trans (hr j)))
  · intro i x hx
    obtain ⟨r,hf,hl,hx'⟩ := (hd i x).mp hx
    have hc (q : R) (hq : f q = label i) (hlq : u < finish q) : last q ∈ (D i).map v := by
      obtain ⟨y,hy⟩ := outs i q hq hlq
      exact mem_map.mpr ⟨y,(hd i _).mpr ⟨q,hq,hlq,hy⟩,hy⟩
    have h := late_deadline opt last eligible ends _ u (past i) _ hc r hf
    rw [card_map, ← ends r, ← hx', clock] at h
    exact Nat.le_of_add_le_add_left h

omit [Fintype α] in
/-- Short representatives complete actual tails, preserving distinct latest
points. All other members lie at or below the exposed cutoff. -/
theorem short_completes {step u m : ℕ} (time : α → ℕ)
    (T : ι → Finset (Finset α)) (early : ι → Finset α)
    (past : ∀ i, ∀ y ∈ early i, time y ≤ u)
    (v : X ↪ α) (z : X → Fin m) (clock : ∀ x, time (v x) = u + tick (z x))
    (hs : Short (candidates T early v) tick step z) :
    ∃ rep : ι → α, Function.Injective rep ∧ ∀ i, u < time (rep i) ∧
      time (rep i) ≤ u + step ∧ ∃ S ∈ T i, rep i ∈ S ∧ S.erase (rep i) ⊆ early i ∧
        ∀ y ∈ S, y ≠ rep i → time y < time (rep i) := by
  obtain ⟨r,hi,hr⟩ := hs
  refine ⟨v ∘ r,v.injective.comp hi,fun i => ?_⟩
  obtain ⟨hm,ht⟩ := hr i
  obtain ⟨S,hS,hx,he⟩ := (mem_filter.mp hm).2
  have hgt : u < time (v (r i)) := by rw [clock]; unfold tick; omega
  refine ⟨hgt,(clock _).le.trans (Nat.add_le_add_left ht _),S,hS,hx,he,?_⟩
  exact fun y hy hn => lt_of_le_of_lt (past i _ (he (mem_erase.mpr ⟨hn,hy⟩))) hgt

end ErdosAsymptotic.Late
