import Microstates.FlowTransport
import Microstates.FlowHost
import Microstates.FlowEmbedding
import Microstates.FlowSeries

namespace Microstates.TheoremFlow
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

open FlowModel FlowTransport
set_option maxHeartbeats 6200000

theorem concrete {F : Finset G} {K : ℝ}
    (hgen : Subgroup.closure (F : Set G) = ⊤) (hF : ∀ g ∈ F, g⁻¹ ∈ F)
    (hc : ∀ j, IsRegularCocycle (c j)) (hr : ∀ j g h, (c j g h).im = 0) (hK : 0 ≤ K)
    (ho : Laplacian.weighted (fun h => ∑ a ∈ F, row c a h) ≤ K • Laplacian.generators F) :
    Statement c (state (H G)) (image G) (noise G) F := by
  refine ⟨fun g => path G (weight c g) 1,FlowSeries.series c hr,?_⟩
  exact FlowEmbedding.exists_embedding c hgen hF hc hr hK ho

variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {τ : FaithfulTracialState A} {u : G →* A} {S : ℕ → A}

theorem integrate (M : Model τ u S) {F : Finset G} {K : ℝ}
    (hgen : Subgroup.closure (F : Set G) = ⊤) (hF : ∀ g ∈ F, g⁻¹ ∈ F)
    (hc : ∀ j, IsRegularCocycle (c j)) (hr : ∀ j g h, (c j g h).im = 0) (hK : 0 ≤ K)
    (ho : Laplacian.weighted (fun h => ∑ a ∈ F, row c a h) ≤ K • Laplacian.generators F) :
    Statement c τ u S F :=
  transport c (FlowHost.model G) M (concrete c hgen hF hc hr hK ho)

end
end Microstates.TheoremFlow
