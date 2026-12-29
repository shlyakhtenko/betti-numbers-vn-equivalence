import Microstates.TwistEmbedding
import Microstates.AllTimes
import Microstates.NoiseKernel

namespace Microstates.NoiseTwist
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

open scoped Classical

theorem embedding (P : G → Alg (H G)) (hp : Twist.Law (image G) P)
    (hk : ∀ g, P g ∈ NoiseKernel.K G) :
    ∃ f : Alg G →⋆ₐ[ℂ] Alg (H G),
      Function.Injective f ∧ (∀ a, (state (H G)).positiveMap (f a) = (state G).positiveMap a) ∧
      (∀ g, f (regular G g).val = P g * image G g) ∧
      ∀ g (y : Alg (H G)), ‖J (f (regular G g).val - image G g - y * image G g)‖ =
        ‖J (P g - 1 - y)‖ := by
  exact TwistEmbedding.extend (state (H G)) (image G) P (AllTimes.complete G)
    (NoiseHost.inv G) hp (fun g => (NoiseKernel.trace G P hp hk g).trans (NoiseHost.reg G g))

end
end Microstates.NoiseTwist
