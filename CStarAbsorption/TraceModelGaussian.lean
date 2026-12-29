import CStarAbsorption.TraceCoordinateRepresentation
import CStarAbsorption.GeneralSingletonSector
import CStarAbsorption.CoarseTensorMap

/-! Exact source row-column expressions in the faithful trace list model. -/
namespace CStarAbsorption
open Complementation MulOpposite
open scoped TensorProduct ComplexOrder
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem traceCoordinate_pointedState (φ : FaithfulTracialState B) (a : B) :
    pointedHeadState (TraceCoordinateIndex φ) (traceCoordinateRepresentation φ a) =
      φ.positiveMap.toLinearMap a := traceCoordinateRepresentation_state φ a

theorem traceCoordinate_columnGram (φ : FaithfulTracialState B) (U : CoarseTensor B) :
    intrinsicColumnGram (pointedHeadState (TraceCoordinateIndex φ))
      (coarseTensorMap (traceCoordinateRepresentation φ).toLinearMap U) =
    traceCoordinateRepresentation φ (intrinsicColumnGram φ.positiveMap.toLinearMap U) := by
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset U
  change intrinsicColumnGram (pointedHeadState (TraceCoordinateIndex φ))
    (coarseTensorMap (traceCoordinateRepresentation φ).toLinearMap
      (∑ i ∈ s, i.1 ⊗ₜ[ℂ] op (unop i.2))) =
    traceCoordinateRepresentation φ (intrinsicColumnGram φ.positiveMap.toLinearMap
      (∑ i ∈ s, i.1 ⊗ₜ[ℂ] op (unop i.2)))
  simp only [map_sum, coarseTensorMap_tmul, intrinsicColumnGram_sum]
  simp only [AlgHom.toLinearMap_apply, StarAlgHom.coe_toAlgHom, ← map_star, ← map_mul,
    traceCoordinate_pointedState, map_smul]

theorem traceCoordinate_rowGram (φ : FaithfulTracialState B) (U : CoarseTensor B) :
    intrinsicRowGram (pointedHeadState (TraceCoordinateIndex φ))
      (coarseTensorMap (traceCoordinateRepresentation φ).toLinearMap U) =
    traceCoordinateRepresentation φ (intrinsicRowGram φ.positiveMap.toLinearMap U) := by
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset U
  change intrinsicRowGram (pointedHeadState (TraceCoordinateIndex φ))
    (coarseTensorMap (traceCoordinateRepresentation φ).toLinearMap
      (∑ i ∈ s, i.1 ⊗ₜ[ℂ] op (unop i.2))) =
    traceCoordinateRepresentation φ (intrinsicRowGram φ.positiveMap.toLinearMap
      (∑ i ∈ s, i.1 ⊗ₜ[ℂ] op (unop i.2)))
  simp only [map_sum, coarseTensorMap_tmul, intrinsicRowGram_sum]
  simp only [AlgHom.toLinearMap_apply, StarAlgHom.coe_toAlgHom, ← map_star, ← map_mul,
    traceCoordinate_pointedState, map_smul]

theorem traceCoordinate_rowColumnSize (φ : FaithfulTracialState B) (U : CoarseTensor B) :
    intrinsicRowColumnSize (pointedHeadState (TraceCoordinateIndex φ))
      (coarseTensorMap (traceCoordinateRepresentation φ).toLinearMap U) =
      intrinsicRowColumnSize φ.positiveMap.toLinearMap U := by
  simp only [intrinsicRowColumnSize, traceCoordinate_columnGram, traceCoordinate_rowGram,
    traceCoordinateRepresentation_norm]

noncomputable def traceModelGaussian (φ : FaithfulTracialState B) :
    CoarseTensor B →ₗ[ℂ] (ListHilbert (TraceCoordinateIndex φ) →L[ℂ]
      ListHilbert (TraceCoordinateIndex φ)) :=
  (generalGaussianTensor (TraceCoordinateIndex φ)).comp
    (coarseTensorMap (traceCoordinateRepresentation φ).toLinearMap)

theorem traceModelGaussian_norm_le (φ : FaithfulTracialState B) (U : CoarseTensor B) :
    ‖traceModelGaussian φ U‖ ≤ intrinsicRowColumnSize φ.positiveMap.toLinearMap U :=
  (generalGaussianTensor_norm_le (TraceCoordinateIndex φ)
    (coarseTensorMap (traceCoordinateRepresentation φ).toLinearMap U)).trans_eq
      (traceCoordinate_rowColumnSize φ U)

theorem traceModelGaussian_lower_bound (φ : FaithfulTracialState B) (U : CoarseTensor B) :
    (1 / 2 : ℝ) * intrinsicRowColumnSize φ.positiveMap.toLinearMap U ≤
      ‖traceModelGaussian φ U‖ := by
  simpa only [traceCoordinate_rowColumnSize] using
    generalGaussianTensor_lower_bound
      (coarseTensorMap (traceCoordinateRepresentation φ).toLinearMap U)

noncomputable def traceModelInclusion (φ : FaithfulTracialState B) :
    B →⋆ₐ[ℂ] (ListHilbert (TraceCoordinateIndex φ) →L[ℂ]
      ListHilbert (TraceCoordinateIndex φ)) :=
  (headAmplificationHom (TraceCoordinateIndex φ)).comp (traceCoordinateRepresentation φ)

theorem traceModelInclusion_norm (φ : FaithfulTracialState B) (a : B) :
    ‖traceModelInclusion φ a‖ = ‖a‖ :=
  (headAmplification_norm (traceCoordinateRepresentation φ a)).trans
    (traceCoordinateRepresentation_norm φ a)

theorem traceModelGaussian_tmul (φ : FaithfulTracialState B) (a b : B) :
    traceModelGaussian φ (a ⊗ₜ[ℂ] op b) =
      traceModelInclusion φ a * semicircularOperator (TraceCoordinateIndex φ) *
        traceModelInclusion φ b := by
  simp only [traceModelGaussian, LinearMap.comp_apply, coarseTensorMap_tmul,
    generalGaussianTensor, coarseSandwich_tmul, traceModelInclusion, StarAlgHom.comp_apply,
    AlgHom.toLinearMap_apply, StarAlgHom.coe_toAlgHom]

end CStarAbsorption
