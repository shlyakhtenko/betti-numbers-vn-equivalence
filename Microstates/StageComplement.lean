import Microstates.GraphCompletion
import Microstates.StageGraph

namespace Microstates.StageComplement
open CStarAbsorption Complementation StageIdentification CanonicalTrace StageGraph
  MatrixFrame BasisTransport
open scoped ComplexOrder Classical
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
set_option maxHeartbeats 2000000

def HasFrame (G : Type) [Group G] : Prop :=
  ∃ l : Alg G →⋆ₐ[ℂ] Alg F, (∀ x, (state F).positiveMap (l x) = (state G).positiveMap x) ∧
    Frame (state F) l.range

theorem frame {G : Type} [Group G] (h : HasGraph G) : HasFrame G := by
  obtain ⟨E,m,d,f⟩ := h
  obtain ⟨l,t,_,fr⟩ := GraphCompletion.extend (state G) (state F) E
    (traceGNSInclusion_surjective_of_normal (groupVonNeumannAlgebra G) (state G)
      (CanonicalTrace.normal G))
    (WickLimit.complete (state F) (traceGNSInclusion_surjective_of_normal
      (groupVonNeumannAlgebra F) (state F) (CanonicalTrace.normal F))) m d f
  exact ⟨l,t,fr⟩

theorem model {G : Type} [Group G] (h : HasFrame G) : Model (state G) := by
  obtain ⟨l,t,fr⟩ := h
  obtain ⟨r,hr⟩ := FirstCoordinate.presents l fr
  exact ⟨l,r,t,hr⟩

theorem fresh (n : ℕ) : HasFrame (CommonStage.P n) := frame (StageGraph.fresh n)
theorem initial (n : ℕ) : HasFrame (StageAttachment.Mid n) := frame (StageGraph.initial n)

attribute [local instance] StageSplit.ab StageSplit.finiteBase

theorem second (n : ℕ) : HasFrame (StageModel.G n) := by
  obtain ⟨j,tj,fr⟩ := initial n
  exact frame (StageGraph.attach (StageAttachment.secondDiagram n)
    (GroupAttachments.secondStage n) j tj fr)

end
end Microstates.StageComplement
