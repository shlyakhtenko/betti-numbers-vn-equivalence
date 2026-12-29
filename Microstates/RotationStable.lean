import Microstates.RotationAction
import Microstates.GeneratedImage

namespace Microstates.RotationStable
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
local notation "J" => traceHilbertInclusion (faithfulTraceOfState (state (H G)))









theorem preserves (hc : ∀ j, IsRegularCocycle (c j)) (g : G) {s t : ℝ} (hs : s ≤ t)
    {x y : Alg (H G)} (hx : x ∈ B c s) (e : Maps (alpha c g t) x y) : y ∈ B c s :=
  GeneratedImage.stable (τ := state (H G)) (S := motion c) (t := s)
    (ActionCandidate.trace c g t)
    (fun _ hr he i => ⟨(g*i.1,i.2),RotationAction.shifted c hc g i hr (he.trans hs)⟩) hx e

end
end Microstates.RotationStable
