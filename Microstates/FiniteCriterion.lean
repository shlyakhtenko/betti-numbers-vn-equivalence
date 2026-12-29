import Microstates.FiniteDimensionFormula
import Microstates.BettiTrace

namespace Microstates.FiniteCriterion
open OrbitInvariant
open CStarAbsorption CanonicalTrace Complementation StageIdentification NoiseHost
  DimensionLower GroupDimension NoiseLower FreeComplements TracialAction
  Filter Topology DiagonalNoise Laplacian CocycleEstimate
open scoped ComplexOrder Microstates.ProductOrder
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
variable {G : Type} [Group G] {m : ℕ} (q : FreeGroup (Fin m) →* G)

variable [DecidableEq G]


variable [Infinite G] [Group.FG G] (hq : Function.Surjective q)
    (sym : ∀ i, ∃ j, generatorsOf q j = (generatorsOf q i)⁻¹)
    (hf : FiniteTest.HasFiniteTest q) (hne : Admissible q)
    (hl : FoxSpectral.LogIntegrable G)
include hq sym hf hne hl

theorem tuple : Betti.betaOne G = 0 ↔ SoficUniform.Bound q := by
  refine ⟨SoficUniform.of_finite_test q hq hf hne hl,fun h => ?_⟩
  exact CanonicalLower.vanishing q hq hne
    (FiniteDimensionFormula.equality q hq sym hf hne).ge (OneBounded.dimension_le _ _ h _)

theorem criterion : Betti.betaOne G = 0 ↔ FiniteOrbit (state G).positiveMap := by
  rw [OrbitInvariant.criterion (state G).normalized (state G).tracial
    (X := X (GroupDimension.left G) q) (CartesianTuple.symmetric _) (OrbitGroup.generates q hq)]
  exact ⟨GroupOrbit.bounded q hq hf hne hl,fun hb =>
    (tuple q hq sym hf hne hl).mpr (OrbitReturn.one _ _ hne hb)⟩

theorem generators :
    Betti.betaOne G = 0 ↔ ∀ {d : ℕ} (Y : Fin d → Alg G), (∀ i, IsSelfAdjoint (Y i)) →
      Generates (state G).positiveMap Y → OneBounded.Tuple (state G).positiveMap.toLinearMap Y := by
  constructor
  · intro h d Y hy gy
    have ha := GeneratedModels.approx (state G).normalized (state G).tracial
      (CartesianTuple.symmetric _) hy (fun i => OrbitGroup.generates q hq _) hne (Jung.cutoff_lt Y)
    exact OrbitReturn.one _ _ ha
      ((OrbitInvariant.criterion (state G).normalized (state G).tracial hy gy).mp
        ((criterion q hq sym hf hne hl).mp h))
  · intro h
    exact (tuple q hq sym hf hne hl).mpr
      (h _ (CartesianTuple.symmetric _) (OrbitGroup.generates q hq))

end
end Microstates.FiniteCriterion
