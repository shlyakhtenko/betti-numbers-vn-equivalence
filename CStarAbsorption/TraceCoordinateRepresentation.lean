import CStarAbsorption.PointedHilbertCoordinates
import CStarAbsorption.TraceLeftMultiplication

/-! Faithful trace-GNS representation in pointed square-summable coordinates. -/
namespace CStarAbsorption
open Complementation
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

noncomputable def traceCoordinates (φ : FaithfulTracialState B) :
    PointedHilbertCoordinates (traceHilbertInclusion (faithfulTraceOfState φ) 1) :=
  pointedHilbertCoordinates _ (traceHilbert_unit_norm φ)

noncomputable abbrev TraceCoordinateIndex (φ : FaithfulTracialState B) :=
  (traceCoordinates φ).indexSet

noncomputable instance traceCoordinateOne (φ : FaithfulTracialState B) :
    One (TraceCoordinateIndex φ) :=
  ⟨⟨traceHilbertInclusion (faithfulTraceOfState φ) 1, (traceCoordinates φ).point_mem⟩⟩

noncomputable def traceCoordinateEquiv (φ : FaithfulTracialState B) :
    TraceHilbert (faithfulTraceOfState φ) ≃ₗᵢ[ℂ] GroupHilbert (TraceCoordinateIndex φ) :=
  (traceCoordinates φ).equiv

theorem traceCoordinateEquiv_unit (φ : FaithfulTracialState B) :
    traceCoordinateEquiv φ (traceHilbertInclusion (faithfulTraceOfState φ) 1) =
      groupDelta (1 : TraceCoordinateIndex φ) := (traceCoordinates φ).map_point

noncomputable def traceCoordinateRepresentation (φ : FaithfulTracialState B) :
    B →⋆ₐ[ℂ] (GroupHilbert (TraceCoordinateIndex φ) →L[ℂ]
      GroupHilbert (TraceCoordinateIndex φ)) :=
  ((traceCoordinateEquiv φ).conjStarAlgEquiv : _ →⋆ₐ[ℂ] _).comp (traceHilbertRepresentation φ)

theorem traceCoordinateRepresentation_norm (φ : FaithfulTracialState B) (a : B) :
    ‖traceCoordinateRepresentation φ a‖ = ‖a‖ :=
  (StarAlgEquiv.norm_map (traceCoordinateEquiv φ).conjStarAlgEquiv
    (traceHilbertRepresentation φ a)).trans
    (traceHilbertRepresentation_norm φ a)

theorem traceCoordinateRepresentation_apply (φ : FaithfulTracialState B) (a : B)
    (ξ : TraceHilbert (faithfulTraceOfState φ)) :
    traceCoordinateRepresentation φ a (traceCoordinateEquiv φ ξ) =
      traceCoordinateEquiv φ (traceHilbertRepresentation φ a ξ) :=
  congrArg (traceCoordinateEquiv φ) (congrArg (traceHilbertRepresentation φ a)
    ((traceCoordinateEquiv φ).symm_apply_apply ξ))

theorem traceCoordinateRepresentation_state (φ : FaithfulTracialState B) (a : B) :
    inner ℂ (groupDelta (1 : TraceCoordinateIndex φ))
      (traceCoordinateRepresentation φ a (groupDelta 1)) = φ.positiveMap a := by
  rw [← traceCoordinateEquiv_unit, traceCoordinateRepresentation_apply,
    (traceCoordinateEquiv φ).inner_map_map]
  exact traceHilbertRepresentation_state φ a

theorem traceCoordinateRepresentation_injective (φ : FaithfulTracialState B) :
    Function.Injective (traceCoordinateRepresentation φ) :=
  (traceCoordinateEquiv φ).conjStarAlgEquiv.injective.comp
    (traceHilbertRepresentation_injective φ)

theorem traceCoordinateRepresentation_cyclic (φ : FaithfulTracialState B) :
    DenseRange (fun a : B => traceCoordinateRepresentation φ a (groupDelta 1)) := by
  have h := (traceCoordinateEquiv φ).surjective.denseRange.comp
    (traceHilbertRepresentation_cyclic φ) (traceCoordinateEquiv φ).continuous
  simpa only [← traceCoordinateEquiv_unit φ, traceCoordinateRepresentation_apply,
    Function.comp_def] using h

end CStarAbsorption
