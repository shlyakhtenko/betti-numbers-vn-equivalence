import Microstates.MotionError
import Microstates.RotationNorm

namespace Microstates.RotationSeries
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


theorem matched (g : G) {t : ℝ} (ht : 0 ≤ t) (E : Finset G) :
    Match c (original c g t E) (rotatedSum c g t E) := by
  unfold original rotatedSum
  exact RotationNorm.sum E (fun h => RotationNorm.sum Finset.univ
    (fun j => (coordinate c ht (h,j)).smul (c j g h)))

def driver (g : G) (t : ℝ) :=
  ∑' h, ∑ j, c j g h • motion c t (h,j)

variable (hr : ∀ j g h, (c j g h).im = 0)
include hr

theorem original_limit (g : G) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (original c g t) atTop (𝓝 (path G (weight c g) t)) := by
  have e (p : G × Fin m) : ((weight c g p : ℝ) : ℂ) = c p.2 g p.1 :=
    Complex.ext rfl (by simp [hr])
  have h := DriverPath.total G (weight c g) t ht
  simp_rw [← Complex.coe_smul,e] at h
  exact h.prod_fiberwise (g := fun a => ∑ j, c j g a • coord G t (a,j))
    (fun a => hasSum_fintype _)

theorem rotated_limit (g : G) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (rotatedSum c g t) atTop (𝓝 (driver c g t)) := by
  exact RotationNorm.transfer_sum (f := original c g t)
    (g := fun h => ∑ j, c j g h • motion c t (h,j))
    (τ := state (H G)) (u := turns c) (BrownianLaw.law G m)
    (fun s _ i => CocyclePath.adapted c s i.1) (matched c g ht) (original_limit c hr g ht)

end
end Microstates.RotationSeries
