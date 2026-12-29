import CStarAbsorption.TraceLeftMultiplication
import CStarAbsorption.TraceCoreDensity
import CStarAbsorption.ModelRealization

/-! Recover the original C*-algebra from the norm closure of a dense GNS core. -/
namespace CStarAbsorption
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem traceHilbertRepresentation_isometry (τ : FaithfulTracialState B) :
    Isometry (traceHilbertRepresentation τ) :=
  AddMonoidHomClass.isometry_of_norm (traceHilbertRepresentation τ)
    (traceHilbertRepresentation_norm τ)

/-- This is norm closure, not the generally larger von Neumann closure. -/
theorem traceCStarCore_range (τ : FaithfulTracialState B)
    (S : StarSubalgebra ℂ B) (hS : Dense (S : Set B)) :
    ((traceHilbertRepresentation τ).comp S.subtype).range.topologicalClosure =
      (traceHilbertRepresentation τ).range :=
  le_antisymm
    (StarSubalgebra.topologicalClosure_minimal
      (fun _ ⟨a, ha⟩ => ⟨a.val, ha⟩)
      (traceHilbertRepresentation_isometry τ).isClosedEmbedding.isClosed_range)
    (fun _ ⟨a, ha⟩ => ha ▸ map_mem_closure
      (traceHilbertRepresentation_isometry τ).continuous (hS a)
      (fun x hx => ⟨⟨x, hx⟩, rfl⟩))

noncomputable def traceCStarCoreEquiv (τ : FaithfulTracialState B)
    (S : StarSubalgebra ℂ B) (hS : Dense (S : Set B)) :
    B ≃⋆ₐ[ℂ] ((traceHilbertRepresentation τ).comp S.subtype).range.topologicalClosure :=
  (StarAlgEquiv.ofInjective (traceHilbertRepresentation τ)
    (traceHilbertRepresentation_injective τ)).trans
      (starSubalgebraCongr (traceCStarCore_range τ S hS).symm)

theorem traceCStarCoreEquiv_apply (τ : FaithfulTracialState B)
    (S : StarSubalgebra ℂ B) (hS : Dense (S : Set B)) (b : B) :
    (traceCStarCoreEquiv τ S hS b : TraceHilbert (faithfulTraceOfState τ) →L[ℂ]
      TraceHilbert (faithfulTraceOfState τ)) = traceHilbertRepresentation τ b := rfl

theorem traceCStarCore_cyclic (τ : FaithfulTracialState B)
    (S : StarSubalgebra ℂ B) (hS : Dense (S : Set B)) :
    DenseRange (cyclicEvaluation ((traceHilbertRepresentation τ).comp S.subtype).toAlgHom
      (traceHilbertInclusion (faithfulTraceOfState τ) 1)) := by
  change DenseRange (fun a : S => traceHilbertRepresentation τ (a : B)
    (traceHilbertInclusion (faithfulTraceOfState τ) 1))
  simpa only [traceHilbertRepresentation_inclusion, mul_one] using
    coreTraceInclusion_dense (faithfulTraceOfState τ) (faithfulTraceOfState_continuous τ) S hS

end CStarAbsorption
