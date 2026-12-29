import Microstates.BundledCorner
import Microstates.SingleCornerStage

namespace Microstates.BundleApplications
set_option Elab.async false
open CStarAbsorption Complementation StageIdentification CanonicalTrace StagePairs StageModel
  StageAttachment SingleCornerStage BundledCorner ShuffleDiagram
open scoped Classical ComplexOrder
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

attribute [local instance] StageSplit.ab StageSplit.finiteBase
set_option maxHeartbeats 1800000

theorem stage (n : ℕ) :
    ∃ p : Alg (Mid n), Bundled (state (Mid n)) p (Fintype.card (second n) : ℂ)⁻¹
      (state (StageModel.G n)) (FreeGroup (AddChar (Additive (second n)) ℂ × Fin 3)) := by
  obtain ⟨p,hp⟩ := SingleCornerStage.realize n
  exact ⟨p,bundle hp⟩

theorem reference (B : Type) [Group B] [Finite B] :
    Bundled (state B) 1 1 (state (T B)) (FreeGroup (Unit × ℕ)) :=
  bundle (ScalarAttachment.reference B)

end
end Microstates.BundleApplications
