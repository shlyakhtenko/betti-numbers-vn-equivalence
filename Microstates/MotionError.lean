import Microstates.GroupedError
import Microstates.RotationMoments

namespace Microstates.MotionError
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


def original (g : G) (t : ℝ) (E : Finset G) :=
  ∑ h ∈ E, ∑ j, c j g h • coord G t (h,j)

def rotatedSum (g : G) (t : ℝ) (E : Finset G) :=
  ∑ h ∈ E, ∑ j, c j g h • motion c t (h,j)

theorem identity (hr : ∀ j g h, (c j g h).im = 0) (g : G) {t : ℝ} (ht : 0 < t) (E : Finset G) :
    ‖J (original c g t E - rotatedSum c g t E)‖^2 =
      2 * ∫ s in (0:ℝ)..t, ∑ h ∈ E, row c g h * defect (‖vec c h‖^2) s := by
  exact GroupedError.identity (state (H G))
    (V := fun s i => U c s i.1) (R := motion c)
    (BrownianLaw.law G m) (fun i => by rw [coord,BrownianNoise.zero,map_zero])
    (fun s _ i => CocyclePath.adapted c s i.1)
    (fun s i => CocyclePath.unit c s i.1) E (fun h j => c j g h) ht
    (fun i => ‖vec c i‖^2) (fun s hs i => CocyclePath.defect c hr i.1 hs)
    (fun i => by
      simpa only [RotationCauchy.approx,RotationDistance.run,InverseRotation.step,
        InverseRotation.increment,star_star,sums,RotatedGrid.sum] using RotatedLimit.limit c ht i)

end
end Microstates.MotionError
