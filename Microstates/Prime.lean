import Microstates.LimitCohomology
import Microstates.ConnectingResult
import Microstates.ExampleLimits
import Microstates.Passage
import Microstates.FactorICC
import Microstates.Presentation

namespace Microstates.Prime
open StageModel StageIdentification ChooseSystem Passage StageChain Examples

theorem pair (connecting : ConnectingResult.Statement)
    (inv : Presentation.Invariance) : TheoremBPrime := by
  obtain ⟨⟨init⟩,onto,into⟩ := ConnectingResult.criterion.mp connecting
  obtain ⟨r,s,hr,hs,⟨φ⟩,⟨ψ⟩⟩ := Passage.tracial init onto into
  letI : ∀ n, Group.ResiduallyFinite (G n) := Residual.stages
  have l := ExampleLimits.shared (maps r) (FactorICC.icc φ) ⟨φ⟩
    (LimitCohomology.vanishes r (fun n => (hr n).1))
  have g := ExampleLimits.shared (maps s) (FactorICC.icc ψ) ⟨ψ⟩
    (LimitCohomology.vanishes s (fun n => (hs n).1))
  have sur (n : ℕ) : Function.Surjective (maps r n (n+1) (Nat.le_succ n)) := by
    rw [successor]
    exact (hr n).2
  refine ExampleLimits.assemble (maps r) (maps s) l g sur ?_ ?_
    (Presentation.exclude inv _ l (generated (maps r) sur))
  · intro n
    rw [successor]
    exact (hs n).2.1
  · intro n
    rw [successor]
    exact (hs n).2.2

end Microstates.Prime
