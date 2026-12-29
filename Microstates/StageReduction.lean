import Microstates.StageApprox
import Microstates.StepComparison
import Microstates.Passage

namespace Microstates.StageReduction
open StageModel CommonStage StageIdentification CStarAbsorption Complementation
  CanonicalTrace ThreeSteps StageTests ChooseSystem
open scoped ComplexOrder
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

set_option maxHeartbeats 6000000

def ApproximateOld : Prop :=
  ∀ n (E : Set (G n →₀ ℂ)), E.Finite → ∀ δ : ℝ, 0 < δ →
    ∃ ψ : Iso (G n) (common n), ∀ x ∈ E,
      gap (state (common n)) (eval (rep ψ) x) (eval (StageApprox.j n) x) < δ

theorem one (old : ApproximateOld) (D : ∀ n, Passage.Step n → Prop)
    (r : ∀ n, Passage.Step n) (C : ∀ n, StageTail.Choice n (r n) (D n)) :
    OneStep (G := G) D := by
  intro n E hE ε he
  obtain ⟨ψ,hψ⟩ := old n E hE (ε/2) (half_pos he)
  exact StepComparison.finite (subgroups n) (StageApprox.j n) (D n)
    (StageApprox.approx n (C n)) E hE he ψ hψ

theorem both (old : ApproximateOld) :
    OneStep (G := G) Passage.quotient ∧ OneStep (G := G) Passage.inclusion :=
  ⟨one old _ SurjectiveStep.step StageTail.ontoChoice,
    one old _ InjectiveStep.step StageTail.intoChoice⟩

end
end Microstates.StageReduction
