import Barrier.RegularDeck

noncomputable section
namespace Barrier.Factory
open Rows Finset Clock ErdosAsymptotic.Grid
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]

open Real Restrict Arena Plant Series
variable (S : Board V I) (q : Rates) (rows : Bool → Finset I)
  {n k U T R : ℕ} [NeZero (size n k)] {A η X B g a K α p m H : ℝ}

def Funded (n k U T R : ℕ) [NeZero (size n k)] (lo hi j₀ : ℕ) (c : Bool)
    (A a K α p m g : ℝ) (allow : I → I → Prop) : Prop :=
  let N := run n k U R S (rows c) (span k U T) 0
  let r := speed S.fresh R
  let L := span k U T
  let G := family rows c j₀
  let Yt := schedule S (100*k) lo hi allow
  ∃ (E F : Finset I) (Y W : Type) (_ : Fintype W)
    (b : Y → V → ℝ) (σ : Sign.Screen Y W (Sign.kernel b univ))
    (z : W → V → Bool) (P : W → Prop)
    (D : Expense N r α n L (off n k) G Yt σ P)
    (h : 0 < part S q (!c) F),
    (∀ i ∈ E, S.live c i) ∧ (∀ i ∈ F, S.live (!c) i) ∧
    (∀ i ∈ E, |velocity r (S.edge i)-n| ≤ g*n) ∧
    (∀ i ∈ F, |velocity r (S.edge i)-n| ≤ g*n) ∧
    m ≤ part S q (!c) F ∧
    Plant.Frame.Chosen.energy univ (prior S q c E (j₀+1) A) (projected S E) a ≤ K ∧
    SelfBound (law S q (!c) F h) (projected S F) a K ∧
    Sign.Full b σ z ∧
    (∀ i ∈ G, (Yt i).Covers N (fun e => e ∈ E) (i.1 ∈ F)) ∧ D.total+p ≤ 1/4

theorem fund (h : Fits n k U T R) (hA : 0 < A) (hs : Pruned q S A n η X B g)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (hsmall : 2*((U:ℝ)+T)*g ≤ 1)
    (hm : 0 < m) {j₀ lo hi : ℕ} {c : Bool} {allow : I → I → Prop}
    (hk : scaleCost A (j₀+1)*160 ≤ K*m) (hk' : scaleCost A (j₀+1) ≤ K)
    (ha : 0 < α) (hp : 0 < p) (hv : 2*g*n ≤ n/H)
    (hgrid : 2*(∑ v, speed S.fresh R v) ≤ k) (hb : rowThreshold A η α p T ≤ n)
    (hf : Funded S q rows n k U T R lo hi j₀ c A a K α p m g allow) :
    priced S rows n k U T R lo hi j₀ c a K α p η X H (X/m) (B/m) allow := by
  obtain ⟨E,F,Y,W,_,b,σ,z,P,D,hf',hE,hF,h₁,h₂,hl,he,he',hz,hc,hd⟩ := hf
  have ht : 0 < η := q.positive.trans_le hs.scale.upper
  let L := span k U T
  let M := indexed S E n k U R L (allowance n η α)
  have hbud := (row_budget S E h hA hs hE hg hsmall h₁ ht ha hp hb).2
  have eq : rowBudget M = rowBudget (run n k U R S E L (allowance n η α)) := by
    exact sum_attach E (fun i => (1/2:ℝ)^(S.edge i).card *
      exp (∑ v ∈ S.edge i, delta (run n k U R S E L (allowance n η α)) L v))
  refine ⟨↥E,↥F,Y,W,inferInstance,inferInstance,inferInstance,inferInstance,
    M,center S F,law S q (!c) F hf',prior S q c E (j₀+1) A,timeMass S q (!c) F (j₀+1) A n k U,
    (fun t => centerCap n k U (j₀+1) t.val),fun e => e ∈ E,b,σ,z,P,D,
    regular S q c E F h hA hs hE hg hsmall h₁ hm hl hk hk' ha hv hgrid he he',
    ?_,?_,fun t i => balance S q (!c) F _ h hA hs hF hf' t.val i,?_,hz,rfl,rfl,
    fun i _ hi => ⟨⟨i,hi⟩,mem_univ _,rfl⟩,?_,hd⟩
  · intro i
    change velocity (speed S.fresh R) (S.edge i) ≤ 2*n
    linarith only [(abs_le.mp (h₂ i i.property)).2,mul_le_mul_of_nonneg_right hg' (Nat.cast_nonneg (α:=ℝ) n)]
  · intro i t j
    exact center_bound (deck S E) univ _ h t j hg hsmall _ (h₂ i i.property)
  · rw [eq];exact hbud
  intro i hi v hv e he ha hcon
  obtain ⟨he',hf''⟩ := hc i hi v hv e he ha hcon
  exact ⟨he',⟨i.1,hf''⟩,rfl⟩

end Barrier.Factory
