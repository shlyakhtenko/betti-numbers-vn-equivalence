import Microstates.VelocitySeries
import Microstates.RotationSeries
import Microstates.PolynomialClip

namespace Microstates.VelocityEndpoint
open TracialAction DiagonalNoise CocycleWeights DriverPath
open CStarAbsorption CanonicalTrace Complementation StageIdentification NoiseHost NoiseLower
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 1800000
variable {G : Type} [Group G] {m : ℕ} (c : Fin m → G → GroupHilbert G)
local notation "W" => PiLp 2 (fun _ : Fin m => GroupHilbert G)

theorem identify {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (g : G) (X : G → Fin m → A) (y : A)
    (hs : HasSum (fun h => ∑ j, c j g h • X h j) y)
    (L : W →ₗᵢ[ℂ] τ.positiveMap.GNS)
    (hl : ∀ h j, L (basic (j,h⁻¹)) = embed τ.positiveMap (X h j)) :
    embed τ.positiveMap y = L (InverseVelocity.vector c g) := by
  let E := (embed τ.positiveMap).mkContinuous 1 (fun x => by
    rw [one_mul]
    exact PolynomialClip.embed_norm_le _ τ.normalized x)
  have a := E.hasSum hs
  have b := L.toContinuousLinearMap.hasSum (VelocitySeries.total c g)
  simp only [map_sum,map_smul,LinearIsometry.coe_toContinuousLinearMap,hl] at a b
  exact a.unique b

local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

theorem endpoint (hr : ∀ j g h, (c j g h).im = 0) (g : G)
    (L : W →ₗᵢ[ℂ] (state (H G)).positiveMap.GNS)
    (hL : ∀ i, L (basic i) = orbit (state (H G)).positiveMap (image G)
      (fun j : Fin m => noise G j) i) :
    embed (state (H G)).positiveMap (path G (weight c g) 1) = L (InverseVelocity.vector c g) := by
  refine identify c (state (H G)) g (fun h j => coord G 1 (h,j)) _
    (RotationSeries.original_limit c hr g zero_le_one) L ?_
  intro h j
  have e : DriverPath.coord G 1 (h,j) = image G h * noise G j.val * image G h⁻¹ := by
    exact (BrownianOrbit.formula G h (BrownianNoise.motion G j 1)).trans
      (congrArg (fun x => image G h * x * image G h⁻¹) (BrownianNoise.endpoint G j))
  refine (hL (j,h⁻¹)).trans ?_
  change embed _ (image G (h⁻¹)⁻¹ * noise G j.val * image G h⁻¹) = _
  rw [inv_inv]
  exact congrArg (embed (state (H G)).positiveMap) e.symm

end
end Microstates.VelocityEndpoint
