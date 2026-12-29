import CStarAbsorption.GeneralHeadClosure
import CStarAbsorption.PointedSemicircularMoments
import CStarAbsorption.TraceModelGaussian
import CStarAbsorption.PairedRealization

/-! Freeness of the actual faithful tracial coefficient image and the closed semicircular factor. -/
namespace CStarAbsorption
open Complementation
open scoped ComplexOrder
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

noncomputable def traceModelFactor (φ : FaithfulTracialState B) (b : Bool) :
    Subalgebra ℂ (ListHilbert (TraceCoordinateIndex φ) →L[ℂ]
      ListHilbert (TraceCoordinateIndex φ)) :=
  if b then (traceModelInclusion φ).toAlgHom.range
  else (headPolynomialFactor (TraceCoordinateIndex φ) false).topologicalClosure

theorem traceModelInclusion_state (φ : FaithfulTracialState B) (a : B) :
    vacuumFunctional (traceModelInclusion φ a) = φ.positiveMap a :=
  (head_vacuum_inner (traceCoordinateRepresentation φ a)).trans
    (traceCoordinateRepresentation_state φ a)

theorem traceModelFactor_le_head (φ : FaithfulTracialState B) (b : Bool) :
    traceModelFactor φ b ≤ (headPolynomialFactor (TraceCoordinateIndex φ) b).topologicalClosure := by
  cases b with
  | false => exact le_rfl
  | true =>
    rintro x ⟨a, rfl⟩
    exact (headPolynomialFactor (TraceCoordinateIndex φ) true).le_topologicalClosure
      ⟨traceCoordinateRepresentation φ a, rfl⟩

theorem traceModel_factors_free (φ : FaithfulTracialState B) :
    FreeFactorFamily (traceModelFactor φ)
      (vacuumFunctionalCLM (TraceCoordinateIndex φ)).toLinearMap := by
  exact freeFactorFamily_pullback (AlgHom.id ℂ _) (traceModelFactor φ)
    (fun b => (headPolynomialFactor (TraceCoordinateIndex φ) b).topologicalClosure)
    (vacuumFunctionalCLM (TraceCoordinateIndex φ)).toLinearMap
    (fun b _ hx => traceModelFactor_le_head φ b hx)
    (general_head_factors_free (TraceCoordinateIndex φ))

theorem traceModel_semicircular_state (φ : FaithfulTracialState B)
    (f : C(SemicircleInterval, ℂ)) :
    vacuumFunctional (semicircularComplexCalculus (TraceCoordinateIndex φ) f) =
      semicircleIntervalComplexIntegral f :=
  pointed_semicircular_state (TraceCoordinateIndex φ) f

end CStarAbsorption
