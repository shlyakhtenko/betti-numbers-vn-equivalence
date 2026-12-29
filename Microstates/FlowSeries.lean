import Microstates.VelocityEndpoint

namespace Microstates.FlowSeries
open CocycleWeights DriverPath
open CStarAbsorption CanonicalTrace Complementation StageIdentification NoiseHost NoiseLower
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 1800000
variable {G : Type} [Group G] {m : ℕ} (c : Fin m → G → GroupHilbert G)
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

theorem series (hr : ∀ j g h, (c j g h).im = 0) (g : G) :
    HasSum (fun h => ∑ j, c j g h • (image G h * noise G j.val * image G h⁻¹))
      (path G (weight c g) 1) := by
  have e (h : G) (j : Fin m) :
      DriverPath.coord G 1 (h,j) = image G h * noise G j.val * image G h⁻¹ :=
    (BrownianOrbit.formula G h (BrownianNoise.motion G j 1)).trans
      (congrArg (fun x => image G h * x * image G h⁻¹) (BrownianNoise.endpoint G j))
  simp_rw [← e]
  exact RotationSeries.original_limit c hr g zero_le_one

end
end Microstates.FlowSeries
