import Microstates.ActionMultiplication
import Microstates.RotationImage

namespace Microstates.RelativeRotation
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







variable (d : Fin m → G → GroupHilbert G) {t : ℝ}

theorem limit (ht : 0 < t) (i : G × Fin m) :
    Limit (state (H G)) (fun r => U c r i.1) (fun r => coord G r i) t (motion c t i) := by
  unfold Limit
  simpa only [RotationChain.sum,InverseRotation.step,InverseRotation.increment,star_star,
    RotatedLimit.sums,RotatedGrid.sum] using RotatedLimit.limit c ht i

theorem relative (ht : 0 < t) (i : G × Fin m) :
    Limit (state (H G)) (fun r => star (U c r i.1) * U d r i.1)
      (fun r => motion c r i) t (motion d t i) :=
  RotationChain.compose (state (H G)) (BrownianLaw.law G m) (RotatedLaw.law c)
    (RotatedLaw.law d) i (RotatedLimit.zero c i) (RotatedLimit.zero d i)
    (U := fun r => U c r i.1) (V := fun r => U d r i.1)
    (fun r _ => CocyclePath.adapted c r i.1) (fun r _ => CocyclePath.adapted d r i.1)
    (fun r _ => CocyclePath.unit c r i.1) (fun r _ => CocyclePath.unit d r i.1)
    ht (limit c ht i) (limit d ht i)

end
end Microstates.RelativeRotation
