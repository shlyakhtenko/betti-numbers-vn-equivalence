import Microstates.FiltrationAction
import Microstates.BrownianAction
import Microstates.RotationStable

namespace Microstates.AllTimes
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
local notation "J" => traceHilbertInclusion (faithfulTraceOfState (state (H G)))










theorem mono (G : Type) [Group G] (m : ℕ) : Monotone (AdaptedLimit.past G m) :=
  TimePast.mono _ _

abbrev ambient (G : Type) [Group G] (m : ℕ) := total (state (H G)) (mono G m)

theorem complete (G : Type) [Group G] : WickLimit.Complete (state (H G)) :=
  WickLimit.complete (state (H G)) (traceGNSInclusion_surjective_of_normal
    (groupVonNeumannAlgebra (H G)) (state (H G)) (CanonicalTrace.normal (H G)))

theorem exists_action (hc : ∀ j, IsRegularCocycle (c j)) :
    ∃ β : Actions G (ambient G m),
      Extends (state (H G)) (mono G m) (BrownianAction.action c hc) β :=
  FiltrationAction.extend (state (H G)) (mono G m) (BrownianAction.action c hc)
    (fun _ t hs => BrownianAction.compatible c hc t hs) (complete G) (BrownianAction.trace c hc)

def action (hc : ∀ j, IsRegularCocycle (c j)) : Actions G (ambient G m) :=
  (exists_action c hc).choose

theorem extends_action (hc : ∀ j, IsRegularCocycle (c j)) :
    Extends (state (H G)) (mono G m) (BrownianAction.action c hc) (action c hc) :=
  (exists_action c hc).choose_spec

end
end Microstates.AllTimes
