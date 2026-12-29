import Microstates.GlobalAction
import Microstates.ActionQuotient

namespace Microstates.BrownianQuotient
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

theorem law (hc : ∀ j, IsRegularCocycle (c j)) {t : ℝ} (ht : 0 ≤ t) :
    QuotientDistance.Law (state (H G)).positiveMap.toLinearMap (B c t) (U c t) :=
  ActionQuotient.law (state (H G)) (AllTimes.action c hc) (pathUnit c t)
    (GlobalAction.trace c hc)
    ((RotationRecovery.included c t).trans (FiltrationAction.contains (state (H G))
      (AllTimes.mono G m) t)) (fun g => GlobalAction.rotated c hc g t)
    (GlobalAction.unit c t) (GlobalAction.cocycle c hc ht)

end
end Microstates.BrownianQuotient
