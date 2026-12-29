import Microstates.NoiseTwist
import Microstates.FlowBound
import Microstates.ScaledVariation

namespace Microstates.FlowEmbedding
open GlobalAction
open AllTimes
open FiltrationAction ActionLaw
open RotationChain
open PrefixPair PairTest
open ActionCandidate DyadicLimit
open FreeComplements CocycleWeights BrownianOrbit
open RotationRecovery TraceGraph
open RotationMoments
open JointRotation CommonRefinement RotatedGrid RotatedLimit CocyclePath
open DyadicUnitary Filter
open scoped Topology
open DyadicMesh NormedSpace DriverPath ProductGrid
open CStarAbsorption CanonicalTrace Complementation StageIdentification NoiseHost
  NoiseLower TimeIncrements TimeVectors FieldSeries FreeConjugation
open scoped ComplexOrder
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
set_option maxHeartbeats 1600000
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
variable {G : Type} [Group G] {m : ℕ} (c : Fin m → G → GroupHilbert G)

open CocycleRates
open scoped Microstates.ProductOrder
set_option synthInstance.maxHeartbeats 120000
local notation "J" => traceHilbertInclusion (faithfulTraceOfState (state (H G)))

open CocycleScale

set_option maxHeartbeats 4800000 in
theorem exists_embedding {F : Finset G} {K : ℝ}
    (hgen : Subgroup.closure (F : Set G) = ⊤) (hF : ∀ g ∈ F, g⁻¹ ∈ F)
    (hc : ∀ j, IsRegularCocycle (c j)) (hr : ∀ j g h, (c j g h).im = 0) (hK : 0 ≤ K)
    (ho : Laplacian.weighted (fun h => ∑ a ∈ F, row c a h) ≤ K • Laplacian.generators F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∃ f : Alg G →⋆ₐ[ℂ] Alg (H G),
      Function.Injective f ∧ (∀ a, (state (H G)).positiveMap (f a) = (state G).positiveMap a) ∧
      ∀ g ∈ F, ‖J (f (regular G g).val - image G g -
        (Complex.I • (Real.sqrt t • path G (weight c g) 1)) * image G g)‖ ≤ C * t := by
  obtain ⟨C,hC,h⟩ := FlowBound.uniform c hgen hF hc hr hK ho
  refine ⟨C,hC,fun t ht => ?_⟩
  obtain ⟨P,hp,hk,he⟩ := h (Real.sqrt t)
  obtain ⟨f,inj,tr,_,dist⟩ := NoiseTwist.embedding P hp hk
  exact ⟨f,inj,tr,fun g hg =>
    (dist g (Complex.I • (Real.sqrt t • path G (weight c g) 1))).trans_le ((he g hg).trans_eq (congrArg (C * ·) (Real.sq_sqrt ht.le)))⟩

end
end Microstates.FlowEmbedding
