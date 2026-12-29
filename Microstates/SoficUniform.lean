import Microstates.TheoremC
import Microstates.OneBounded
import Microstates.SoficDeterminant

namespace Microstates.SoficUniform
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

variable {G : Type} [Group G] [DecidableEq G] [Infinite G] [Group.FG G]
    {m : ℕ} (q : FreeGroup (Fin m) →* G) (hq : Function.Surjective q)

def Bound : Prop :=
  OneBounded.Tuple (state G).positiveMap.toLinearMap (X (GroupDimension.left G) q)

include hq

theorem of_finite_test (hf : FiniteTest.HasFiniteTest q) (hne : Admissible q)
    (hd : FoxSpectral.LogIntegrable G) (hz : Betti.betaOne G = 0) : Bound q := by
  obtain ⟨B,hB⟩ := NoiseComparison.uniform q hq hf hne hd
  exact ⟨B,by simpa only [hz,add_zero,one_mul] using hB⟩

theorem uniform (hf : FiniteTest.HasFiniteTest q) (hs : Sofic.IsSofic G) :
    CanonicalUpper.Uniform q :=
  NoiseComparison.uniform q hq hf (GroupDimension.of_sofic q hs) (SoficDeterminant.logIntegrable hs)

theorem criterion [Group.IsFinitelyPresented G]
    (sym : ∀ i, ∃ j, generatorsOf q j = (generatorsOf q i)⁻¹) (hs : Sofic.IsSofic G) :
    Betti.betaOne G = 0 ↔ Bound q := by
  constructor
  · obtain ⟨r,hr⟩ := TransferRelators.finite q hq
    exact of_finite_test q hq (FiniteTest.of_presentation q hq r hr)
      (GroupDimension.of_sofic q hs) (SoficDeterminant.logIntegrable hs)
  · intro h
    have hle : value q (GroupDimension.of_sofic q hs) ≤ 1 :=
      OneBounded.dimension_le _ _ h _
    exact CanonicalLower.vanishing q hq _ (TheoremC.sofic q hq sym hs).ge hle

end
end Microstates.SoficUniform
