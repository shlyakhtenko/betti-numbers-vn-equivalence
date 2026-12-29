import Microstates.RelativeApproximation
import Microstates.FiniteGelfand
import Microstates.AbelianModel

namespace Microstates.AbelianApproximation
open CStarAbsorption Complementation CanonicalTrace StageIdentification Filter
  ThreeSteps BasisTransport ImageBasis AmalgamShuffle
open scoped ComplexOrder Classical
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
variable {P Q A C : Type}
    [CStarAlgebra P] [PartialOrder P] [StarOrderedRing P]
    [CStarAlgebra Q] [PartialOrder Q] [StarOrderedRing Q]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CommCStarAlgebra C] [PartialOrder C] [StarOrderedRing C] [FiniteDimensional ℂ C]
    (γ : FaithfulTracialState C) (τ : FaithfulTracialState Q)
    (μ : FaithfulTracialState P) (σ : FaithfulTracialState A)
    (l : C →⋆ₐ[ℂ] Q) (m : C →⋆ₐ[ℂ] P) (J : Q →⋆ₐ[ℂ] A) (K : P →⋆ₐ[ℂ] A)

theorem model : Model γ := by
  obtain ⟨I,inst,⟨e⟩⟩ := FiniteGelfand.diagonal C
  exact AbelianModel.model γ e

set_option maxHeartbeats 1800000 in
theorem pointwise
    (e : Alg F ≃⋆ₐ[ℂ] Q) (te : ∀ x, τ.positiveMap (e x) = (state F).positiveMap x)
    (f : Alg F ≃⋆ₐ[ℂ] P) (tf : ∀ x, μ.positiveMap (f x) = (state F).positiveMap x)
    (hl : ∀ c, τ.positiveMap (l c) = γ.positiveMap c)
    (hm : ∀ c, μ.positiveMap (m c) = γ.positiveMap c)
    (hJ : ∀ x, σ.positiveMap (J x) = τ.positiveMap x)
    (hK : ∀ x, σ.positiveMap (K x) = μ.positiveMap x)
    (agree : K.comp m = J.comp l)
    (ha : Function.Surjective (traceGNSInclusion σ))
    (free : CornerWord.Free σ (centered σ l J K.range))
    (gen : ∀ S : StarSubalgebra ℂ A, J.range ≤ S → K.range ≤ S →
      ∀ a ε, 0 < ε → ∃ y ∈ S, gap σ y a < ε) :
    ∃ θ : ℕ → Q ≃⋆ₐ[ℂ] A, (∀ n x, σ.positiveMap (θ n x) = τ.positiveMap x) ∧
      (∀ n c, θ n (l c) = J (l c)) ∧
      ∀ x ε, 0 < ε → ∀ᶠ n in atTop, gap σ (θ n x) (J x) < ε := by
  exact RelativeApproximation.pointwise γ τ μ σ l m J K (model γ)
    e te f tf hl hm hJ hK agree ha free gen

end
end Microstates.AbelianApproximation
