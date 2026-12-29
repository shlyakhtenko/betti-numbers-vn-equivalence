import CStarAbsorption.CoarseTensorMap
import CStarAbsorption.CoarseInnerDerivation
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Faithful transport of coarse tensor operations -/
namespace CStarAbsorption

open MulOpposite
open scoped TensorProduct

variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]

theorem coarseTensorMap_injective (ρ : A →ₗ[ℂ] B) (hρ : Function.Injective ρ) :
    Function.Injective (coarseTensorMap ρ) := by
  apply TensorProduct.map_injective_of_flat_flat _ _ hρ
  exact (opLinearEquiv ℂ).injective.comp (hρ.comp (opLinearEquiv ℂ).symm.injective)

theorem coarseTensorMap_left (ρ : A →ₐ[ℂ] B) (a : A) (U : CoarseTensor A) :
    coarseTensorMap ρ.toLinearMap (coarseLeft A a U) =
      coarseLeft B (ρ a) (coarseTensorMap ρ.toLinearMap U) := by
  induction U using TensorProduct.induction_on with
  | zero => simp [coarseLeft]
  | tmul b c =>
    obtain ⟨c, rfl⟩ := op_surjective c
    simp [coarseLeft_tmul, coarseTensorMap_tmul]
  | add U V hU hV => simp only [coarseLeft, mul_add, map_add] at *; rw [hU, hV]

theorem coarseTensorMap_right (ρ : A →ₐ[ℂ] B) (a : A) (U : CoarseTensor A) :
    coarseTensorMap ρ.toLinearMap (coarseRight A U a) =
      coarseRight B (coarseTensorMap ρ.toLinearMap U) (ρ a) := by
  induction U using TensorProduct.induction_on with
  | zero => simp [coarseRight]
  | tmul b c =>
    obtain ⟨c, rfl⟩ := op_surjective c
    rw [coarseRight_tmul, coarseTensorMap_tmul, coarseTensorMap_tmul, coarseRight_tmul]
    change ρ b ⊗ₜ[ℂ] op (ρ (c*a)) = ρ b ⊗ₜ[ℂ] op (ρ c * ρ a)
    rw [map_mul]
  | add U V hU hV => simp only [coarseRight, mul_add, map_add] at *; rw [hU, hV]

theorem coarseTensorMap_partialRight (ρ : A →ₗ[ℂ] B) (τ : B →ₗ[ℂ] ℂ)
    (U : CoarseTensor A) :
    ρ (coarsePartialRight A (τ.comp ρ) U) =
      coarsePartialRight B τ (coarseTensorMap ρ U) := by
  induction U using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    obtain ⟨b, rfl⟩ := op_surjective b
    simp only [coarsePartialRight_tmul, coarseTensorMap_tmul, map_smul, LinearMap.comp_apply]
  | add U V hU hV => simp only [map_add, hU, hV]

theorem coarseTensorMap_partialLeft (ρ : A →ₗ[ℂ] B) (τ : B →ₗ[ℂ] ℂ)
    (U : CoarseTensor A) :
    ρ (coarsePartialLeft A (τ.comp ρ) U) =
      coarsePartialLeft B τ (coarseTensorMap ρ U) := by
  induction U using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    obtain ⟨b, rfl⟩ := op_surjective b
    simp only [coarsePartialLeft_tmul, coarseTensorMap_tmul, map_smul, LinearMap.comp_apply]
  | add U V hU hV => simp only [map_add, hU, hV]

theorem coarseTensorMap_innerDerivation (ρ : A →ₐ[ℂ] B) (Q : CoarseTensor A) (a : A) :
    coarseTensorMap ρ.toLinearMap ((coarseInnerDerivation A Q).toLinearMap a) =
      (coarseInnerDerivation B (coarseTensorMap ρ.toLinearMap Q)).toLinearMap (ρ a) := by
  simp only [coarseInnerDerivation_apply, map_sub, coarseTensorMap_left, coarseTensorMap_right]

variable [StarRing A] [StarModule ℂ A] [StarRing B] [StarModule ℂ B]

theorem coarseTensorMap_dagger (ρ : A →⋆ₐ[ℂ] B) (U : CoarseTensor A) :
    coarseTensorMap ρ.toLinearMap (coarseDagger A U) =
      coarseDagger B (coarseTensorMap ρ.toLinearMap U) := by
  induction U using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    obtain ⟨b, rfl⟩ := op_surjective b
    simp only [coarseDagger_tmul, coarseTensorMap_tmul, unop_op]
    change ρ (star b) ⊗ₜ[ℂ] op (ρ (star a)) = star (ρ b) ⊗ₜ[ℂ] op (star (ρ a))
    rw [map_star, map_star]
  | add U V hU hV => simp only [map_add, hU, hV]

theorem coarseTensorMap_reflect_skew (ρ : A →⋆ₐ[ℂ] B) (hρ : Function.Injective ρ)
    (Q : CoarseTensor A)
    (hQ : coarseDagger B (coarseTensorMap ρ.toLinearMap Q) = -coarseTensorMap ρ.toLinearMap Q) :
    coarseDagger A Q = -Q := by
  apply coarseTensorMap_injective ρ.toLinearMap hρ
  rw [coarseTensorMap_dagger, map_neg]
  exact hQ

end CStarAbsorption
