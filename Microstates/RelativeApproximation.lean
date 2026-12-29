import Microstates.TraceOnto
import CStarAbsorption.NormalGNSOnto
import Microstates.BasisTransport

/-! The approximation assertion for two copies of the infinite free group
factor, with one remaining free complement model for the given trace. -/
namespace Microstates.RelativeApproximation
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
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C] [FiniteDimensional ℂ C]
    (γ : FaithfulTracialState C) (τ : FaithfulTracialState Q)
    (μ : FaithfulTracialState P) (σ : FaithfulTracialState A)
    (l : C →⋆ₐ[ℂ] Q) (m : C →⋆ₐ[ℂ] P) (J : Q →⋆ₐ[ℂ] A) (K : P →⋆ₐ[ℂ] A)

set_option maxHeartbeats 1800000 in
theorem pointwise (model : Model γ)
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
  have hq := TraceOnto.transport (state F) τ (e : Alg F →⋆ₐ[ℂ] Q) e.surjective te
    (traceGNSInclusion_surjective_of_normal (groupVonNeumannAlgebra F) (state F)
      (CanonicalTrace.normal F))
  obtain ⟨r,hr⟩ := BasisTransport.factor τ γ model e te l hl
  obtain ⟨s,hs⟩ := BasisTransport.factor μ γ model f tf m hm
  have k := ImageBasis.image μ σ m s K hK hs
  rw [agree] at k
  exact AmalgamShuffle.pointwise τ σ l r J K.range (push s K) hq ha hJ hr k free gen

end
end Microstates.RelativeApproximation
