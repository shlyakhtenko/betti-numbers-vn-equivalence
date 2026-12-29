import Microstates.GroupOrbit
import Microstates.OrbitGroup
import Microstates.OrbitReturn
import Microstates.SymmetricGenerators

namespace Microstates.BettiOrbit
open OrbitInvariant TracialAction StageDensity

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

variable {G : Type} [Group G] [Infinite G] [Group.FG G] [Group.IsFinitelyPresented G]


theorem criterion (hs : Sofic.IsSofic G) :
    Betti.betaOne G = 0 ↔ FiniteOrbit (state G).positiveMap := by
  classical
  obtain ⟨m,q,hq,sym⟩ := SymmetricGenerators.exists_tuple G
  rw [OrbitInvariant.criterion (state G).normalized (state G).tracial
    (X := X (GroupDimension.left G) q) (CartesianTuple.symmetric _) (OrbitGroup.generates q hq)]
  exact ⟨GroupOrbit.sofic q hq hs,fun hb =>
    (SoficUniform.criterion q hq sym hs).mpr
      (OrbitReturn.one _ _ (GroupDimension.of_sofic q hs) hb)⟩

theorem tracial {H : Type} [Group H] [Infinite H] [Group.FG H] [Group.IsFinitelyPresented H]
    (hs : Sofic.IsSofic G) (hs' : Sofic.IsSofic H) (e : Iso G H) :
    Betti.betaOne G = 0 ↔ Betti.betaOne H = 0 := by
  rw [criterion hs,criterion hs']
  exact OrbitInvariant.invariant e.e (φ := (state G).positiveMap)
    (ψ := (state H).positiveMap) e.trace

end
end Microstates.BettiOrbit
