import Microstates.DoubleAttachment
import Microstates.FinalStage

namespace Microstates.FreshIso
open CStarAbsorption Complementation StageIdentification CanonicalTrace BasisTransport
  DoubleAttachment GroupAttachments CommonStage StagePairs AttachmentReduction
open scoped ComplexOrder Classical
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
attribute [local instance] StageSplit.ab StageSplit.finiteBase
set_option maxHeartbeats 3200000
variable (n : ℕ)

theorem allRows : Stage (allDiagram n) :=
  stage _ (StageSeparation.separate _ (CornerFamily.realize _ (fun _ => rfl)
    (StageFactors.attached (allBlock n) (group n).subtype_injective)
    (AbelianProduct.split _ _)))

theorem added : Stage (addedDiagram n) := by
  letI : Countable (P n) := StageDiagram.count (CommonStage.fresh n)
  exact stage _ (StageSeparation.separate _ (CornerFamily.realize _ (fun _ => rfl)
    (StageFactors.attached (addSecond n) (injective n))
    (AbelianProduct.split _ _)))

theorem big : Nonempty (Iso (Big n) F) :=
  FinalStage.identify (addedDiagram n) (injective n) (added n)
    (AbsoluteStage.fresh_icc n) (StageComplement.fresh n)

theorem same : Nonempty (Iso (P n) (Big n)) := by
  obtain ⟨three⟩ := RankIso.countable (Fin 3)
  obtain ⟨six⟩ := RankIso.countable (Fin 3 × Bool)
  let r := update (reverseIso six) (reverseIso three)
  apply stageIso (StageAttachment.freshDiagram n) (Big n) (GroupAttachments.fresh n)
  exact RankChange.replace (allRows n) r.e r.trace

theorem fresh : Nonempty (Iso (P n) F) := by
  obtain ⟨a⟩ := big n
  obtain ⟨b⟩ := same n
  exact ⟨update a (reverseIso b)⟩

theorem connecting : ConnectingResult.Statement := FinalStage.connecting fresh

end
end Microstates.FreshIso
