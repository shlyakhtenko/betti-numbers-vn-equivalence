import Microstates.FiniteCenterModels
import Microstates.BettiOrbit
import Microstates.CornerState

namespace Microstates.BettiTrace
open OrbitInvariant CStarAbsorption CanonicalTrace Complementation
  DimensionLower GroupDimension MinimalTrace MicrostateProfile
open scoped ComplexOrder
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
local instance (D : Type) [Group D] :
    IsClosed ((groupVonNeumannAlgebra D).toStarSubalgebra : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (M D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

variable {G : Type} [Group G] [Group.FG G] (hs : Sofic.IsSofic G)
    {n : ℕ} {Y : Fin n → M G} (hy : ∀ i, IsSelfAdjoint (Y i))

include hs hy

theorem models :
    Approximable (state G).positiveMap.toLinearMap Y (Jung.cutoff Y) := by
  classical
  obtain ⟨m,q,hq,_⟩ := SymmetricGenerators.exists_tuple G
  exact GeneratedModels.approx (state G).normalized (state G).tracial
    (CartesianTuple.symmetric _) hy (fun i => OrbitGroup.generates q hq _)
    (GroupDimension.of_sofic q hs) (Jung.cutoff_lt Y)

variable [Infinite G] [Group.IsFinitelyPresented G]
    (fd : FiniteDimensional ℂ (FCCenter.Z G)) (hg : Generates (state G).positiveMap Y)

include fd hg

theorem criterion (ψ : FaithfulTracialState (M G)) :
    Betti.betaOne G = 0 ↔ OrbitRate.Bounded ψ.positiveMap.toLinearMap Y :=
  (BettiOrbit.criterion hs).trans
    ((OrbitInvariant.criterion (state G).normalized (state G).tracial hy hg).trans
      (FiniteCenterModels.transfer (groupVonNeumannAlgebra G) fd Y (state G) hy hg
        (models hs hy) ψ))

theorem corner {H : Type} [Group H] {m : ℕ} {r : Matrix (Fin m) (Fin m) (M H)}
    (D : CornerChart.Chart (M G) (Matrix (Fin m) (Fin m) (M H)) r) :
    Betti.betaOne G = 0 ↔ OrbitRate.Bounded (CornerState.state D).positiveMap.toLinearMap Y :=
  criterion hs hy fd hg (CornerState.state D)

end
end Microstates.BettiTrace
