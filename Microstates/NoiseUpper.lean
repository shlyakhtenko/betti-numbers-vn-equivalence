import Microstates.FlowLower
import Microstates.CanonicalUpper
namespace Microstates.NoiseUpper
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

def ComparisonAt : Prop :=
  ∃ C, Comparison (state (H G)).positiveMap.toLinearMap (X (image G) q)
    (score (state (H G)).positiveMap (X (image G) q) (fun i => noise G i)) C

theorem upper [Infinite G] [Group.FG G]
    (hq : Function.Surjective q) (hf : FiniteTest.HasFiniteTest q)
    (hne : Admissible q) (hc : ComparisonAt q) :
    value q hne ≤ 1 + Betti.betaOne G ∧ (FoxSpectral.LogIntegrable G → CanonicalUpper.Uniform q) :=
  CanonicalUpper.upper (state (H G)).positiveMap (image G) q (noise G)
    (state (H G)).tracial hq hf (state (H G)).normalized (GroupDimension.faithful (state (H G)))
    hne (standard G) (pieces G) (NoiseHost.independent G) (mem G) (symmetric G)
    (NoiseGenerators.base_mem G) (NoiseHost.inv G) (NoiseHost.reg G) hc

theorem equality [Infinite G] [Group.FG G]
    (hq : Function.Surjective q) (rels : Finset (FreeGroup (Fin m)))
    (pres : q.ker = Subgroup.normalClosure (rels : Set _))
    (F : Finset G) (hF : Set.range (generatorsOf q) = (F : Set G))
    (sym : ∀ g ∈ F, g⁻¹ ∈ F) (hne : Admissible q) (hc : ComparisonAt q) :
    value q hne = 1 + Betti.betaOne G :=
  le_antisymm (upper q hq (FiniteTest.of_presentation q hq rels pres) hne hc).1
    (FlowLower.lower q hq rels pres F hF sym hne)

open MatrixTower QuotientLift

theorem of_embedding [Infinite G] [Group.FG G]
    (hq : Function.Surjective q) (rels : Finset (FreeGroup (Fin m)))
    (pres : q.ker = Subgroup.normalClosure (rels : Set _))
    (F : Finset G) (hF : Set.range (generatorsOf q) = (F : Set G))
    (sym : ∀ g ∈ F, g⁻¹ ∈ F) (hc : ComparisonAt q)
    {R U : Type} [CStarAlgebra R] [CStarAlgebra U]
    [PartialOrder R] [StarOrderedRing R] [Nontrivial R] {τ : R →ₚ[ℂ] ℂ}
    (D : Tower τ) (tr : ∀ a b, τ (a*b) = τ (b*a))
    (f : Filter ℕ) [f.NeBot] (p : Seq R →⋆ₐ[ℂ] U) (hp : Function.Surjective p)
    (σ : U →ₗ[ℂ] ℂ) (hu : ∀ z : Seq R, Tendsto (fun k => τ (z k)) f (𝓝 (σ (p z))))
    (π : (groupVonNeumannAlgebra G).toStarSubalgebra →⋆ₐ[ℂ] U)
    (hπ : ∀ a, σ (π a) = groupVectorFunctional a.val) :
    value q (GroupDimension.of_embedding q D tr f p hp σ hu π hπ) = 1 + Betti.betaOne G :=
  equality q hq rels pres F hF sym _ hc

theorem sofic_uniform [Infinite G] [Group.FG G]
    (hq : Function.Surjective q) (hf : FiniteTest.HasFiniteTest q)
    (hs : Sofic.IsSofic G) (hc : ComparisonAt q) (hd : FoxSpectral.LogIntegrable G) :
    CanonicalUpper.Uniform q :=
  (upper q hq hf (GroupDimension.of_sofic q hs) hc).2 hd

end
end Microstates.NoiseUpper
