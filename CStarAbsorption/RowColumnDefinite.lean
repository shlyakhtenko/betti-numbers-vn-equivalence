import CStarAbsorption.RowColumnBimodule
import CStarAbsorption.CoarseTensorRealization

/-! # Faithfulness of the creation tensor realization -/
namespace CStarAbsorption
open scoped TensorProduct
open MulOpposite Complementation
variable {G : Type*} [Group G]

noncomputable def reducedTraceVector (G : Type*) [Group G] :
    reducedGroupAlgebra G →ₗ[ℂ] GroupHilbert G :=
  ((ContinuousLinearMap.apply ℂ (GroupHilbert G) (groupDelta (1 : G))).comp
    (reducedGroupAlgebra G).toSubalgebra.toSubmodule.subtypeL).toLinearMap

theorem reducedTraceVector_inner (a b : reducedGroupAlgebra G) :
    inner ℂ (reducedTraceVector G a) (reducedTraceVector G b) =
      canonicalTrace G (star a * b) :=
  (groupVectorFunctional_star_mul a.val b.val).symm

theorem reducedTraceVector_injective : Function.Injective (reducedTraceVector G) := by
  have hz (a : reducedGroupAlgebra G) (ha : reducedTraceVector G a = 0) : a = 0 := by
    apply (canonicalTrace_faithful a).mp
    rw [← reducedTraceVector_inner, ha, inner_zero_left]
  intro a b h
  apply sub_eq_zero.mp
  apply hz
  rw [map_sub, h, sub_self]

noncomputable def creationVector (G : Type*) [Group G] :
    CoarseTensor (reducedGroupAlgebra G) →ₗ[ℂ] ListHilbert G :=
  (ContinuousLinearMap.apply ℂ (ListHilbert G) (vacuum G)).toLinearMap.comp
    (creationTensor G)

theorem creationVector_tmul_inner (a b c d : reducedGroupAlgebra G) :
    inner ℂ (creationVector G (a ⊗ₜ[ℂ] op b))
      (creationVector G (c ⊗ₜ[ℂ] op d)) =
      canonicalTrace G (star a * c) * canonicalTrace G (star b * d) := by
  change inner ℂ ((reducedInclusionCLM G a * creation G * reducedInclusionCLM G b) (vacuum G))
    ((reducedInclusionCLM G c * creation G * reducedInclusionCLM G d) (vacuum G)) = _
  rw [← vacuumFunctional_star_mul]
  have h := sandwich_creation_gram (reducedInclusionAmbient G) (creation G)
    (canonicalTrace G).toLinearMap (fun x => creation_reduced_compression x) a b c d
  change vacuumFunctional (star (reducedInclusionAmbient G a * creation G * reducedInclusionAmbient G b) *
    (reducedInclusionAmbient G c * creation G * reducedInclusionAmbient G d)) = _
  rw [h]
  have he : reducedInclusionAmbient G (star b) *
      (canonicalTrace G (star a * c) • 1) * reducedInclusionAmbient G d =
      canonicalTrace G (star a * c) • reducedInclusionCLM G (star b * d) := by
    simp only [mul_smul_comm, smul_mul_assoc, mul_one, ← map_mul]
    rfl
  change vacuumFunctional (reducedInclusionAmbient G (star b) *
    (canonicalTrace G (star a * c) • 1) * reducedInclusionAmbient G d) = _
  rw [he, vacuumFunctional_smul]
  change canonicalTrace G (star a * c) *
    vacuumFunctionalCLM G (reducedInclusionCLM G (star b * d)) = _
  rw [vacuumFunctional_inclusion]

theorem creationVector_inner (U V : CoarseTensor (reducedGroupAlgebra G)) :
    inner ℂ (creationVector G U) (creationVector G V) =
      inner ℂ (coarseTensorRealization (reducedTraceVector G) U)
        (coarseTensorRealization (reducedTraceVector G) V) := by
  induction U using TensorProduct.induction_on with
  | zero => simp only [map_zero, inner_zero_left]
  | tmul a b =>
    induction V using TensorProduct.induction_on with
    | zero => simp only [map_zero, inner_zero_right]
    | tmul c d =>
      change inner ℂ (creationVector G (a ⊗ₜ[ℂ] op (unop b)))
        (creationVector G (c ⊗ₜ[ℂ] op (unop d))) = _
      rw [creationVector_tmul_inner]
      simp only [coarseTensorRealization, TensorProduct.map_tmul, LinearMap.comp_apply,
        LinearEquiv.coe_coe, TensorProduct.inner_tmul,
        reducedTraceVector_inner]
      rfl
    | add V W hV hW => simp only [map_add, inner_add_right, hV, hW]
  | add U W hU hW => simp only [map_add, inner_add_left, hU, hW]

theorem creationVector_eq_zero_iff (U : CoarseTensor (reducedGroupAlgebra G)) :
    creationVector G U = 0 ↔ U = 0 := by
  constructor
  · intro h
    have hp := creationVector_inner U U
    rw [h, inner_zero_left] at hp
    have hz : coarseTensorRealization (reducedTraceVector G) U = 0 :=
      (inner_self_eq_zero).mp hp.symm
    apply coarseTensorRealization_injective (reducedTraceVector G) reducedTraceVector_injective
    rw [(coarseTensorRealization (reducedTraceVector G)).map_zero]
    exact hz
  · rintro rfl
    exact (creationVector G).map_zero

theorem rowColumnSize_eq_zero_iff (U : CoarseTensor (reducedGroupAlgebra G)) :
    rowColumnSize G U = 0 ↔ U = 0 := by
  constructor
  · intro h
    have hL : ‖creationTensor G U‖ = 0 := by
      unfold rowColumnSize at h
      have hR := norm_nonneg (annihilationTensor G U)
      have hL := norm_nonneg (creationTensor G U)
      linarith
    apply (creationVector_eq_zero_iff U).mp
    change creationTensor G U (vacuum G) = 0
    rw [norm_eq_zero.mp hL, ContinuousLinearMap.zero_apply]
  · rintro rfl
    exact rowColumnSize_zero G

theorem creationVector_injective : Function.Injective (creationVector G) := by
  intro U V h
  apply sub_eq_zero.mp
  apply (creationVector_eq_zero_iff (U - V)).mp
  rw [map_sub, h, sub_self]

theorem gaussianTensor_eq_zero_iff (U : CoarseTensor (reducedGroupAlgebra G)) :
    gaussianTensor G U = 0 ↔ U = 0 := by
  constructor
  · intro h
    have hb := gaussianTensor_lower_bound U
    rw [h, norm_zero] at hb
    apply (rowColumnSize_eq_zero_iff U).mp
    have hn := rowColumnSize_nonneg G U
    linarith
  · rintro rfl
    exact (gaussianTensor G).map_zero

end CStarAbsorption
