import Microstates.MildDriver
import Microstates.MildRecovery

namespace Microstates.MildMotion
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

open MildWeights MildDamping FiniteChange
local notation "J" => traceHilbertInclusion (faithfulTraceOfState (state (H G)))
variable (g : G) {t : ℝ} (ht : 0 < t)

include ht

theorem change_limit (F : Finset (G × Fin m)) :
    Tendsto (fun n => J (original F (coord G) (z (weight c g) t) (fun s => U c s g) t n -
      rotated F (motion c) (z (weight c g) t) (fun s i => U c s i.1) (fun s => U c s g) t n))
      atTop (𝓝 0) := by
  refine FiniteChange.limit (state (H G)) (BrownianLaw.law G m) (RotatedLaw.law c)
    (fun s _ i => CocyclePath.adapted c s i.1) (fun s _ i => CocyclePath.unit c s i.1)
    (fun s _ => CocyclePath.adapted c s g) (fun s _ => CocyclePath.unit c s g)
    ht ?_ (RotatedLimit.zero c) ?_ F _ (fun i => |weight c g i|) ?_
  · intro i
    rw [coord,BrownianNoise.zero,map_zero]
  · intro i
    simpa only [RotationCauchy.approx,RotationDistance.run,InverseRotation.step,
      InverseRotation.increment,star_star,sums,RotatedGrid.sum] using RotatedLimit.limit c ht i
  · exact fun i s hs => MildWeights.bound _ _ _ i hs.2

theorem approximation [Countable G] :
    ∃ (F : ℕ → Finset (G × Fin m)) (n : ℕ → ℕ), Tendsto F atTop atTop ∧ Tendsto n atTop atTop ∧
      Tendsto (fun k => TraceDistance.square (state (H G)).positiveMap.toLinearMap
        (rotated (F k) (motion c) (z (weight c g) t) (fun s i => U c s i.1) (fun s => U c s g)
          t (n k) - (U c t g - decay (t*(‖weight c g‖^2/2)) • (1:Alg (H G))))) atTop (𝓝 0) :=
  MildDiagonal.diagonal (state (H G)) (BrownianLaw.law G m)
    (fun s _ => CocyclePath.adapted c s g) (fun s _ => CocyclePath.unit c s g)
    ht (z (weight c g) t) (fun i => (weight c g i)^2)
    (fun i s hs => (pow_le_pow_left₀ (norm_nonneg _)
      (MildWeights.bound (weight c g) t s i hs.2) 2).trans_eq (sq_abs _))
    (FieldSeries.square _) (MildPath.actual G (weight c g) t) _
    (MildDriver.original_limit G (weight c g) ht) (MildPath.limit G (weight c g) ht)
    (change_limit c g ht)

end
end Microstates.MildMotion
