import Barrier.Budget

noncomputable section
namespace Barrier.Matrix
open Finset
variable {A V X : Type*} [Fintype A] [Fintype V] [Fintype X]

abbrev Space (A V : Type*) (k : ℕ) := A × (Fin k → V) × (Fin k → V)
abbrev Idx (k : ℕ) := Fin k × Fin k

def record (p : Channel X A) (q : Channel X V) (k : ℕ) (x : X) : Law (Space A V k) :=
  (p.sample x).pair (((q.sample x).iid (Fin k)).pair ((q.sample x).iid (Fin k)))

def predict (f : A → V → V → V → ℝ) {k : ℕ} (i : Idx k) (z : Space A V k) :=
  f z.1 (z.2.1 i.1) (z.2.2 i.2)

variable (μ : Law X) (p : Channel X A) (q : Channel X V) (f : A → V → V → V → ℝ) {k : ℕ}

def signal := μ.avg (fun x => (p.sample x).avg (fun a =>
  (q.sample x).avg (fun b => (q.sample x).avg (fun c =>
    gram q.base (f a b c) (q.g x)))))

theorem one (i : Idx k) : corr μ q (record p q k) (predict f i) = signal μ p q f := by
  simp only [corr,record,predict,Law.pair_avg,signal]
  congr 1
  funext x
  congr 1
  funext a
  rw [← Law.iid_one (q.sample x) i.1 (fun b => (q.sample x).avg (fun c => gram q.base (f a b c) (q.g x)))]
  congr 1
  funext w
  exact Law.iid_one _ i.2 (fun c => gram q.base (f a (w i.1) c) (q.g x))

theorem diag (i : Idx k) {R : ℝ} (h : ∀ a b c, q.base.avg (fun v => f a b c v ^ 2) ≤ R) :
    cost μ (record p q k) q.base (predict f i) (predict f i) ≤ R := by
  refine (μ.mono (g := fun _ => R) fun x => ?_).trans_eq (μ.const _)
  refine (Law.mono _ (g := fun _ => R) fun z => ?_).trans_eq (Law.const _ _)
  simpa only [gram,predict,← sq] using h z.1 (z.2.1 i.1) (z.2.2 i.2)

def twice (α : Law A) (ν : Law V) (g : A → V → V → V → ℝ) (i j : Idx k) :=
  α.avg (fun a => (ν.iid (Fin k)).avg (fun b => (ν.iid (Fin k)).avg (fun c =>
    gram q.base (g a (b i.1) (c i.2)) (g a (b j.1) (c j.2)))))

omit [Fintype X] in
theorem swap (α : Law A) (ν : Law V) (i j : Idx k) :
    twice q α ν f i j =
      twice q α ν (fun a b c => f a c b) i.swap j.swap := by
  unfold twice
  congr 1
  funext a
  rw [Law.commute]
  rfl

omit [Fintype X] in
theorem common (α : Law A) (ν : Law V) {i j : Idx k} (h : i.1 = j.1) (hh : i.2 ≠ j.2) :
    twice q α ν f i j =
      α.avg (fun a => ν.avg (fun b => ν.avg (fun c => ν.avg (fun d =>
        gram q.base (f a b c) (f a b d))))) := by
  unfold twice
  simp only [h]
  congr 1
  funext a
  rw [← Law.iid_one ν j.1 (fun b => ν.avg (fun c => ν.avg (fun d => gram q.base (f a b c) (f a b d))))]
  congr 1
  funext w
  exact Law.iid_two ν hh (fun c d => gram q.base (f a (w j.1) c) (f a (w j.1) d))

omit [Fintype X] in
theorem separate (α : Law A) (ν : Law V) {i j : Idx k} (h : i.1 ≠ j.1) (hh : i.2 ≠ j.2) :
    twice q α ν f i j =
      α.avg (fun a => (ν.pair ν).avg (fun b => (ν.pair ν).avg (fun c =>
        gram q.base (f a b.1 b.2) (f a c.1 c.2)))) := by
  unfold twice
  simp only [Law.pair_avg]
  congr 1
  funext a
  refine Eq.trans ?_ (Eq.trans (Law.iid_two ν h (fun b b' => ν.avg (fun c => ν.avg (fun d =>
    gram q.base (f a b c) (f a b' d))))) ?_)
  · congr 1
    funext w
    exact Law.iid_two ν hh (fun c d => gram q.base (f a (w i.1) c) (f a (w j.1) d))
  · congr 1
    funext b
    exact Law.commute ν ν (fun b' c => ν.avg (fun d => gram q.base (f a b c) (f a b' d)))

end Barrier.Matrix
