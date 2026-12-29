import Microstates.RankCoefficient
import Microstates.RankMoments
import Microstates.ScalarReference
import CStarAbsorption.Corollary42Infinite

namespace Microstates.RankIso
open CStarAbsorption Complementation StageIdentification CanonicalTrace CyclicFamily
  CountableWick FreeConjugation
open scoped ComplexOrder Classical
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
set_option maxHeartbeats 2800000

open RankCoefficient RankGrouping

theorem countable (I : Type) [Countable I] [Nontrivial I] :
    Nonempty (Iso (FreeGroup I) F) := by
  obtain ⟨f⟩ := nonempty_embedding_nat I
  obtain ⟨i,j,ne⟩ := exists_pair_ne I
  obtain ⟨k,hk,sub⟩ := coefficient f
  obtain ⟨s,sa,law,mem,_,_⟩ := CountableWick.family
  let X := fun i : ℕ => s (2*i+1+1)
  have hx (i : ℕ) : X i ∈ pieces (some i) :=
    RankGrouping.inc (j := some (2*i+1)) (by simp [row]) (mem (some (2*i+1)))
  letI := closedStarSubalgebra_starOrderedRing (RankCore.core k X)
  obtain ⟨_,e,_,_,tr,_,_⟩ :=
    freeGroup_infinite_semicircular_family_spatial_isomorphism
      (RankCore.coeff k X) (RankCore.family k X)
      (closedStageState (state F) (RankCore.core k X)) hk
      (RankMoments.law (state F) k X (fun i => sa (2*i+1+1)) (fun i => law (2*i+1+1)))
      (RankMoments.free (state F) k X pieces RankGrouping.closed sub hx grouped)
      (RankCore.generate k X) i j ne
  exact ⟨⟨e,tr⟩⟩

theorem two : Nonempty (Iso Passage.FreeTwo F) := countable (Fin 2)

open StageAttachment AttachmentReduction BundledReduction
attribute [local instance] StageSplit.ab StageSplit.finiteBase

theorem connecting (fresh : ∀ n, HasStage (freshDiagram n) F)
    (finalStage : ∀ n, Final F n) : ConnectingResult.Statement := by
  obtain ⟨e⟩ := two
  exact ScalarReference.connecting (reverseIso e) fresh finalStage

end
end Microstates.RankIso
