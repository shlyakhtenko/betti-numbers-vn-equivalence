import Microstates.RotatedLaw
import Microstates.ReverseIntegral

namespace Microstates.RotationRecovery
open RotationMoments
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



def B := TimePast.W (state (H G)) (motion c)

theorem included (t : ℝ) : B c t ≤ AdaptedLimit.past G m t :=
  ReverseIntegral.included (state (H G)) (motion c) (coord G (m := m)) t
    (fun r _ _ => RotatedLimit.adapted c r)

theorem equal {t : ℝ} (h : ∀ s ≥ 0, s ≤ t → ∀ g, U c s g ∈ B c s) :
    AdaptedLimit.past G m t = B c t := by
  refine ReverseIntegral.recover (state (H G)) (S := coord G (m := m))
    (R := motion c) (BrownianLaw.law G m) (RotatedLaw.law c)
    (fun r i => U c r i.1) (fun r _ i => CocyclePath.adapted c r i.1)
    (fun r _ i => CocyclePath.unit c r i.1) ?_ (RotatedLimit.zero c) ?_
    (fun r hr he i => h r hr he i.1)
  · intro i
    rw [coord,BrownianNoise.zero,map_zero]
  intro s hs i
  simpa only [RotationCauchy.approx,RotationDistance.run,InverseRotation.step,
    InverseRotation.increment,star_star,sums,RotatedGrid.sum] using RotatedLimit.limit c hs i

end
end Microstates.RotationRecovery
