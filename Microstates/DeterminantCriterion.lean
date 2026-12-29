import Microstates.FiniteCriterion

namespace Microstates.DeterminantCriterion
open OrbitInvariant MatrixTower QuotientLift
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


variable [Infinite G] [Group.FG G]

theorem of_embedding (hq : Function.Surjective q)
    (sym : ∀ i, ∃ j, generatorsOf q j = (generatorsOf q i)⁻¹)
    (hf : FiniteTest.HasFiniteTest q) (hl : FoxSpectral.LogIntegrable G)
    {R U : Type} [CStarAlgebra R] [CStarAlgebra U]
    [PartialOrder R] [StarOrderedRing R] [Nontrivial R] {τ : R →ₚ[ℂ] ℂ}
    (D : Tower τ) (tr : ∀ a b, τ (a*b) = τ (b*a))
    (f : Filter ℕ) [f.NeBot] (p : Seq R →⋆ₐ[ℂ] U) (hp : Function.Surjective p)
    (σ : U →ₗ[ℂ] ℂ) (hu : ∀ z : Seq R, Tendsto (fun k => τ (z k)) f (𝓝 (σ (p z))))
    (π : (groupVonNeumannAlgebra G).toStarSubalgebra →⋆ₐ[ℂ] U)
    (hπ : ∀ a, σ (π a) = groupVectorFunctional a.val) :
    (Betti.betaOne G = 0 ↔ FiniteOrbit (state G).positiveMap) ∧
    (Betti.betaOne G = 0 ↔ ∀ {d : ℕ} (Y : Fin d → Alg G), (∀ i, IsSelfAdjoint (Y i)) →
      Generates (state G).positiveMap Y → OneBounded.Tuple (state G).positiveMap.toLinearMap Y) := by
  have hne := GroupDimension.of_embedding q D tr f p hp σ hu π hπ
  exact ⟨FiniteCriterion.criterion q hq sym hf hne hl,
    FiniteCriterion.generators q hq sym hf hne hl⟩

end
end Microstates.DeterminantCriterion
