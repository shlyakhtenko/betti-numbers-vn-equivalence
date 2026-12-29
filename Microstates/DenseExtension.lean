import CStarAbsorption.TraceGNSBoundedApproximation
import Microstates.DenseBicommutant

/-! Extension from common polynomial data to normal tracial realizations. -/
namespace Microstates.DenseExtension
open DensePair
open CStarAbsorption
open scoped ComplexOrder
noncomputable section
variable {R A B : Type} [Ring R] [StarRing R] [Algebra ℂ R]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (τ : FaithfulTracialState A) (σ : FaithfulTracialState B)
    (f : R →⋆ₐ[ℂ] A) (g : R →⋆ₐ[ℂ] B)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)
local notation "K" => traceHilbertInclusion (faithfulTraceOfState σ)

def identify (h : Function.Surjective (traceGNSInclusion τ)) :
    A ≃⋆ₐ[ℂ] (operatorBicommutant (traceHilbertRepresentation τ).range).toStarSubalgebra :=
  StarAlgEquiv.ofBijective (traceGNSInclusion τ)
    ⟨fun _ _ e => traceHilbertRepresentation_injective τ (congrArg Subtype.val e),h⟩

set_option maxHeartbeats 1400000 in
theorem extend (ha : Function.Surjective (traceGNSInclusion τ))
    (hb : Function.Surjective (traceGNSInclusion σ))
    (hf : DenseImage τ f) (hg : DenseImage σ g)
    (ht : ∀ x, τ.positiveMap (f x) = σ.positiveMap (g x)) :
    ∃ θ : A ≃⋆ₐ[ℂ] B, (∀ a, σ.positiveMap (θ a) = τ.positiveMap a) ∧
      ∀ x, θ (f x) = g x := by
  obtain ⟨e,e1,he⟩ := spatial τ σ f g hf hg ht
  let d := operatorSubalgebraEquivOfImage e.conjStarAlgEquiv
    (operatorBicommutant (traceHilbertRepresentation τ).range).toStarSubalgebra
    (operatorBicommutant (traceHilbertRepresentation σ).range).toStarSubalgebra
    (DenseBicommutant.image τ σ f g hf hg e he)
  let θ := ((identify τ ha).trans d).trans (identify σ hb).symm
  have h (a : A) : traceHilbertRepresentation σ (θ a) =
      e.conjStarAlgEquiv (traceHilbertRepresentation τ a) := by
    have q : identify σ hb (θ a) = d (identify τ ha a) :=
      (identify σ hb).apply_symm_apply _
    exact congrArg Subtype.val q
  refine ⟨θ,?_,fun x => traceHilbertRepresentation_injective σ ((h (f x)).trans (he x))⟩
  intro a
  rw [← traceHilbertRepresentation_state σ,h,← e1]
  change inner ℂ (e (J 1)) (e (traceHilbertRepresentation τ a (e.symm (e (J 1))))) = _
  rw [LinearIsometryEquiv.symm_apply_apply,e.inner_map_map]
  exact traceHilbertRepresentation_state τ a

end
end Microstates.DenseExtension
