import Microstates.ConnectingLimits
import Microstates.UnboundedFinite
import Microstates.LimitLift
import Microstates.LimitBetti

namespace Microstates.DirectPrime
open StageModel StageIdentification Passage StageChain Examples

theorem exclude (r : ∀ n, Step n) (h : ∀ n, quotient n (r n)) :
    ¬ Presented (Limit r) := by
  intro pres
  have sur (n : ℕ) : Function.Surjective (maps r n (n+1) (Nat.le_succ n)) := by
    rw [successor]
    exact (h n).2
  obtain ⟨n,f,hf⟩ := LimitLift.retract (maps r) (LimitStages.quotient (maps r) sur) pres
  exact UnboundedFinite.impossible r (fun i => (h i).1) n f hf.injective

theorem pair : TheoremBPrime := by
  obtain ⟨r,s,hr,hs,⟨φ⟩,⟨ψ⟩⟩ := ConnectingLimits.tracial
  letI : ∀ n, Group.ResiduallyFinite (G n) := Residual.stages
  have l := ExampleLimits.shared (maps r) (FactorICC.icc φ) ⟨φ⟩
    (LimitCohomology.vanishes r (fun n => (hr n).1))
  have g := ExampleLimits.shared (maps s) (FactorICC.icc ψ) ⟨ψ⟩
    (LimitCohomology.vanishes s (fun n => (hs n).1))
  have sur (n : ℕ) : Function.Surjective (maps r n (n+1) (Nat.le_succ n)) := by
    rw [successor]
    exact (hr n).2
  refine ExampleLimits.assemble (maps r) (maps s) l g sur ?_ ?_
    (exclude r hr)
  · intro n
    rw [successor]
    exact (hs n).2.1
  · intro n
    rw [successor]
    exact (hs n).2.2

theorem numerical :
    ∃ (Λ Γ : Type) (_ : Group Λ) (_ : Group Γ), Pair Λ Γ ∧
      RestrictionBetti.beta Λ = 0 ∧ RestrictionBetti.beta Γ = 0 :=
  LimitBetti.examples pair

end Microstates.DirectPrime
