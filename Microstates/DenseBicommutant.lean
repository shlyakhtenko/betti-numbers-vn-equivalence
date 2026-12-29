import Microstates.DensePair
import CStarAbsorption.BicommutantInclusion
import CStarAbsorption.SpatialBicommutant

/-! L² density generates the entire tracial bicommutant. -/
namespace Microstates.DenseBicommutant
open DensePair
open CStarAbsorption
open scoped ComplexOrder
noncomputable section
variable {R A B : Type} [Ring R] [StarRing R] [Algebra ℂ R]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (τ : FaithfulTracialState A) (σ : FaithfulTracialState B)
    (f : R →⋆ₐ[ℂ] A) (g : R →⋆ₐ[ℂ] B)
local notation "Opτ" => (TraceHilbert (faithfulTraceOfState τ) →L[ℂ] TraceHilbert (faithfulTraceOfState τ))
local notation "Opσ" => (TraceHilbert (faithfulTraceOfState σ) →L[ℂ] TraceHilbert (faithfulTraceOfState σ))
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)
local notation "K" => traceHilbertInclusion (faithfulTraceOfState σ)

def core := ((traceHilbertRepresentation τ).comp f).range

set_option maxHeartbeats 900000 in
theorem full (hf : DenseImage τ f) :
    (operatorBicommutant (core τ f) : Set Opτ) =
      (operatorBicommutant (traceHilbertRepresentation τ).range : Set Opτ) := by
  let P := operatorBicommutant (core τ f)
  have sub : P.toStarSubalgebra ≤
      (operatorBicommutant (traceHilbertRepresentation τ).range).toStarSubalgebra := by
    apply generatedBicommutant_mono
    rintro _ ⟨x,rfl⟩
    exact ⟨f x,rfl⟩
  apply Set.Subset.antisymm sub
  have hd : DenseRange (fun a : P.toStarSubalgebra => a.val (J 1)) := by
    apply (dense τ f hf).mono
    rintro _ ⟨x,rfl⟩
    have hx : traceHilbertRepresentation τ (f x) ∈ (P : Set Opτ) := by
      unfold P
      rw [operatorBicommutant_coe]
      exact Set.subset_centralizer_centralizer ⟨x,rfl⟩
    refine ⟨⟨_,hx⟩,?_⟩
    change traceHilbertRepresentation τ (f x) (J 1) = J (f x)
    rw [traceHilbertRepresentation_inclusion,mul_one]
  intro T hT
  obtain ⟨a,ha⟩ := traceGNSSubalgebra_onto_of_dense_vectors τ P sub P.toStarSubalgebra.subtype
    (fun a => sub a.property) (fun _ => rfl) hd T hT
  change a.val = T at ha
  rw [← ha]; exact a.property

theorem image (hf : DenseImage τ f) (hg : DenseImage σ g)
    (e : TraceHilbert (faithfulTraceOfState τ) ≃ₗᵢ[ℂ] TraceHilbert (faithfulTraceOfState σ))
    (he : ∀ x, e.conjStarAlgEquiv (traceHilbertRepresentation τ (f x)) =
        traceHilbertRepresentation σ (g x)) :
    e.conjStarAlgEquiv '' (operatorBicommutant (traceHilbertRepresentation τ).range : Set Opτ) =
      (operatorBicommutant (traceHilbertRepresentation σ).range : Set Opσ) := by
  rw [← full τ f hf,← full σ g hg]
  apply spatial_image_bicommutant
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨x,(he x).symm⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,⟨x,rfl⟩,he x⟩

end
end Microstates.DenseBicommutant
