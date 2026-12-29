import Microstates.FinitePacking
import Microstates.NoiseComparison

namespace Microstates.FiniteDimensionFormula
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
include hq

theorem lower (test : FiniteTest.HasFiniteTest q)
    (F : Finset G) (hF : Set.range (generatorsOf q) = (F : Set G))
    (sym : ∀ g ∈ F, g⁻¹ ∈ F) (hne : Admissible q) :
    1 + Betti.betaOne G ≤ value q hne := by
  refine FinitePacking.lower (state (H G)).positiveMap (image G) q (noise G)
    (state (H G)).tracial hq test F hF (state (H G)).normalized
    (GroupDimension.faithful (state (H G))) hne (standard G) (pieces G)
    (NoiseHost.independent G) (NoiseLower.mem G) (NoiseLower.symmetric G)
    (NoiseGenerators.base_mem G) (NoiseHost.inv G) (NoiseHost.reg G) ?_
  apply NoiseMotion.integration (state (H G)).positiveMap (image G) q (noise G)
    (state (H G)).tracial hq (NoiseHost.inv G) (NoiseLower.symmetric G)
    (state (H G)).normalized (state (H G)).faithful (NoiseGenerators.family G).choose_spec.2.2.2 F
  exact UnitaryPath.motion (state (H G)).positiveMap (image G) q (noise G) (state (H G)).tracial
    (NoiseHost.inv G) F hF sym (NoiseFlow.paths q F (FlowLower.flow q hq F hF sym))

variable (sym : ∀ i, ∃ j, generatorsOf q j = (generatorsOf q i)⁻¹)
include sym

theorem equality (test : FiniteTest.HasFiniteTest q) (hne : Admissible q) :
    value q hne = 1 + Betti.betaOne G := by
  let F := Finset.univ.image (generatorsOf q)
  have he : Set.range (generatorsOf q) = (F : Set G) := by ext; simp [F]
  refine le_antisymm (NoiseUpper.upper q hq test hne (NoiseComparison.comparison q hne)).1
    (lower q hq test F he ?_ hne)
  intro g hg
  obtain ⟨i,rfl⟩ := (show g ∈ Set.range (generatorsOf q) by rw [he]; exact hg)
  exact (show (generatorsOf q i)⁻¹ ∈ (F : Set G) by rw [← he]; exact sym i)

theorem rational (h : RationalTest.FinitelyGenerated q) (hne : Admissible q) :
    value q hne = 1 + Betti.betaOne G :=
  equality q hq sym (FiniteTest.of_rational q hq h) hne

theorem discrete {n : ℕ} (hn : 0 < n) (h : IntegralRows.Discrete G (Fin m) n)
    (hne : Admissible q) : value q hne = 1 + Betti.betaOne G :=
  equality q hq sym (FiniteTest.of_discrete q hq hn h) hne

end
end Microstates.FiniteDimensionFormula
