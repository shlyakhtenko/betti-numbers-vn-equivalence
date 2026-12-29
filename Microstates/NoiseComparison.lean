import Microstates.EntropyComparison
import Microstates.NoiseUpper
namespace Microstates.NoiseComparison
open NoiseUpper
open CanonicalUpper EntropyFromFisher JacobianScore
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

theorem comparison (hne : Admissible q) : ComparisonAt q := by
  have hk := GroupDimension.transfer q (state (H G)).positiveMap (image G)
    (state (H G)).normalized (state (H G)).tracial (GroupDimension.faithful (state (H G)))
    (NoiseHost.inv G) (NoiseHost.reg G) hne
  exact EntropyComparison.comparison (state (H G)).positiveMap (X (image G) q) (noise G)
    (state (H G)).normalized (state (H G)).tracial (CartesianTuple.symmetric _)
    (NoiseLower.symmetric G) (standard G) (pieces G) (NoiseHost.independent G)
    (CartesianTuple.inside _ (fun i => NoiseGenerators.base_mem G (generatorsOf q i)))
    (NoiseLower.mem G) hk

theorem equality [Infinite G] [Group.FG G]
    (hq : Function.Surjective q) (rels : Finset (FreeGroup (Fin m)))
    (pres : q.ker = Subgroup.normalClosure (rels : Set _))
    (F : Finset G) (hF : Set.range (generatorsOf q) = (F : Set G))
    (sym : ∀ g ∈ F, g⁻¹ ∈ F) (hne : Admissible q) :
    value q hne = 1 + Betti.betaOne G :=
  NoiseUpper.equality q hq rels pres F hF sym hne (comparison q hne)

theorem uniform [Infinite G] [Group.FG G]
    (hq : Function.Surjective q) (hf : FiniteTest.HasFiniteTest q)
    (hne : Admissible q) (hd : FoxSpectral.LogIntegrable G) : CanonicalUpper.Uniform q :=
  (NoiseUpper.upper q hq hf hne (comparison q hne)).2 hd

end
end Microstates.NoiseComparison
