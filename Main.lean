import Asymptotic
import Barrier.Financing
import Barrier.HighDegree
import Barrier.NormalStop
import Barrier.Success
import Barrier.Targets
import Barrier.Finish
import EXPERIMENTS.CheckAll

/-! The two unrestricted colouring theorems are in
Barrier.Finish. Here we give both divergence conclusions together. -/
namespace Barrier
open ErdosAsymptotic Filter

theorem target_meaning :
    (Goal901 ↔ Tendsto (fun n => (m n : ℝ) / ((2:ℝ)^n * Real.sqrt n)) atTop atTop) ∧
    (Goal629 ↔ Tendsto (fun n => (Nlist n : ℝ) / ((2:ℝ)^n * Real.sqrt n)) atTop atTop) ∧
    (Goal901 ↔ Goal629) := ⟨semantic901,semantic629,goals_equivalent⟩

theorem flagship :
    Tendsto (fun n => (m n : ℝ) / ((2:ℝ)^n * Real.sqrt n)) atTop atTop ∧
    Tendsto (fun n => (Nlist n : ℝ) / ((2:ℝ)^n * Real.sqrt n)) atTop atTop :=
  ⟨m_diverges,list_diverges⟩

end Barrier
