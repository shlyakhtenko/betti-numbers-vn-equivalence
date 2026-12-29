import Microstates.LimitBound
import Microstates.RotationSeries
import Microstates.CutRotation

namespace Microstates.InfiniteError
open FreeComplements
open scoped Microstates.ProductOrder
set_option synthInstance.maxHeartbeats 120000
open MotionError RotationMoments CocycleWeights
open CocycleRates RotationEstimate
open JointRotation CommonRefinement RotatedGrid RotatedLimit CocyclePath
open DyadicUnitary Filter
open scoped Topology
open DyadicMesh NormedSpace DriverPath ProductGrid
open CStarAbsorption CanonicalTrace Complementation StageIdentification NoiseHost
  NoiseLower TimeIncrements TimeVectors FieldSeries FreeConjugation
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 1600000
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
variable {G : Type} [Group G] {m : ℕ} (c : Fin m → G → GroupHilbert G)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState (state (H G)))


variable (hr : ∀ j g h, (c j g h).im = 0) (hc : ∀ j, IsRegularCocycle (c j))
    {F : Finset G} {K : ℝ} (hK : 0 ≤ K)
    (ho : Laplacian.weighted (fun h => ∑ a ∈ F, row c a h) ≤ K • Laplacian.generators F)
    {g : G} {t : ℝ}

include hr hc hK ho

theorem bound (hg : g ∈ F) (ht : 0 < t) :
    ‖J (path G (weight c g) t - RotationSeries.driver c g t)‖ ≤
      Real.sqrt (K * ∑ a ∈ F, ‖vec c a‖^2) * t := by
  refine LimitBound.sqrt_bound (state (H G)) (RotationSeries.original_limit c hr g ht.le)
    (RotationSeries.rotated_limit c hr g ht.le) hK ht
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun E => ?_)
  exact (MotionError.identity c hr g ht E).trans_le (CutRotation.bound c hc hK ho ht.le hg E)

theorem variation (hg : g ∈ F) (ht : 0 < t) :
    ‖J (U c t g - 1 - Complex.I • RotationSeries.driver c g t)‖ ≤
      (DyadicVariation.constant G (weight c g) +
        Real.sqrt (K * ∑ a ∈ F, ‖vec c a‖^2)) * t := by
  exact LimitBound.triangle (state (H G)) (CocyclePath.variation c g ht)
    (bound c hr hc hK ho hg ht)

end
end Microstates.InfiniteError
