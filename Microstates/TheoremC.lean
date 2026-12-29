import Microstates.NoiseComparison
import Microstates.TransferRelators

namespace Microstates.TheoremC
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
    [Group.IsFinitelyPresented G] {m : ℕ} (q : FreeGroup (Fin m) →* G)
    (hq : Function.Surjective q) (sym : ∀ i, ∃ j, generatorsOf q j = (generatorsOf q i)⁻¹)
include hq sym

theorem equality (hne : Admissible q) : value q hne = 1 + Betti.betaOne G := by
  obtain ⟨rels,hrels⟩ := TransferRelators.finite q hq
  let F := Finset.univ.image (generatorsOf q)
  have he : Set.range (generatorsOf q) = (F : Set G) := by ext; simp [F]
  refine NoiseComparison.equality q hq rels hrels F he ?_ hne
  intro g hg
  obtain ⟨i,rfl⟩ := (show g ∈ Set.range (generatorsOf q) by rw [he]; exact hg)
  exact (show (generatorsOf q i)⁻¹ ∈ (F : Set G) by rw [← he]; exact sym i)

theorem sofic (hs : Sofic.IsSofic G) :
    value q (GroupDimension.of_sofic q hs) = 1 + Betti.betaOne G :=
  equality q hq sym _

theorem of_embedding
    {R U : Type} [CStarAlgebra R] [CStarAlgebra U]
    [PartialOrder R] [StarOrderedRing R] [Nontrivial R] {τ : R →ₚ[ℂ] ℂ}
    (D : Tower τ) (tr : ∀ a b, τ (a*b) = τ (b*a))
    (f : Filter ℕ) [f.NeBot] (p : Seq R →⋆ₐ[ℂ] U) (hp : Function.Surjective p)
    (σ : U →ₗ[ℂ] ℂ) (hu : ∀ z : Seq R, Tendsto (fun k => τ (z k)) f (𝓝 (σ (p z))))
    (π : (groupVonNeumannAlgebra G).toStarSubalgebra →⋆ₐ[ℂ] U)
    (hπ : ∀ a, σ (π a) = groupVectorFunctional a.val) :
    value q (GroupDimension.of_embedding q D tr f p hp σ hu π hπ) = 1 + Betti.betaOne G :=
  equality q hq sym _

end
end Microstates.TheoremC
