import Microstates.SoficUniform
import Microstates.NoiseControl

namespace Microstates.GroupOrbit
open NoiseHost NoiseLower
open CStarAbsorption CanonicalTrace Complementation StageIdentification DimensionLower
  GroupDimension Filter Topology MatrixTower QuotientLift
open scoped ComplexOrder Microstates.ProductOrder
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

variable {G : Type} [Group G] [DecidableEq G] [Infinite G]
    {m : ℕ} (q : FreeGroup (Fin m) →* G) (hq : Function.Surjective q)

include hq

theorem control (hl : FoxSpectral.LogIntegrable G) :
    OrbitSpread.Control (state G).positiveMap.toLinearMap (X (GroupDimension.left G) q) := by
  have he := GroupDimension.spaces q (state (H G)).positiveMap (image G)
    (state (H G)).normalized (state (H G)).tracial (GroupDimension.faithful (state (H G)))
    (NoiseHost.inv G) (NoiseHost.reg G)
  unfold OrbitSpread.Control
  unfold GroupDimension.models at he
  rw [he]
  exact NoiseControl.control q (image G) (state (H G)).positiveMap (state (H G)).normalized
    (state (H G)).tracial hq (NoiseHost.inv G) (NoiseHost.reg G) (NoiseHost.independent G)
    (NoiseGenerators.base_mem G) (noise G 0) (NoiseLower.mem G 0)
    (WickChain.centered (standard G 0))
    (WickChain.variance (standard G 0) (state (H G)).normalized) hl

theorem bounded [Group.FG G] (hf : FiniteTest.HasFiniteTest q) (hne : Admissible q)
    (hl : FoxSpectral.LogIntegrable G) (hz : Betti.betaOne G = 0) :
    OrbitRate.Bounded (state G).positiveMap.toLinearMap (X (GroupDimension.left G) q) :=
  OrbitSpread.bounded _ _ hne (SoficUniform.of_finite_test q hq hf hne hl hz) (control q hq hl)

theorem sofic [Group.FG G] [Group.IsFinitelyPresented G]
    (hs : Sofic.IsSofic G) (hz : Betti.betaOne G = 0) :
    OrbitRate.Bounded (state G).positiveMap.toLinearMap (X (GroupDimension.left G) q) := by
  obtain ⟨r,hr⟩ := TransferRelators.finite q hq
  exact bounded q hq (FiniteTest.of_presentation q hq r hr)
    (GroupDimension.of_sofic q hs) (SoficDeterminant.logIntegrable hs) hz

end
end Microstates.GroupOrbit
