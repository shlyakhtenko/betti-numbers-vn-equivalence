import CStarAbsorption.SingletonSector

/-! # Outer bimodule estimates for row-column size -/
namespace CStarAbsorption
open scoped TensorProduct
open MulOpposite Complementation

variable {A O : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
  [Ring O] [Algebra ℂ O] [StarRing O]

theorem coarseSandwich_outer_left (ρ : A →⋆ₐ[ℂ] O) (z : O) (a : A)
    (U : CoarseTensor A) :
    coarseSandwich ρ z (coarseLeft A a U) = ρ a * coarseSandwich ρ z U := by
  induction U using TensorProduct.induction_on with
  | zero => simp [coarseLeft]
  | tmul b c =>
    simp [coarseLeft, coarseSandwich, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
  | add U V hU hV =>
    simp only [coarseLeft, mul_add, map_add] at *
    rw [hU, hV]

theorem coarseSandwich_outer_right (ρ : A →⋆ₐ[ℂ] O) (z : O) (b : A)
    (U : CoarseTensor A) :
    coarseSandwich ρ z (coarseRight A U b) = coarseSandwich ρ z U * ρ b := by
  induction U using TensorProduct.induction_on with
  | zero => simp [coarseRight]
  | tmul a c =>
    simp [coarseRight, coarseSandwich, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
  | add U V hU hV =>
    simp only [coarseRight, mul_add, map_add, add_mul] at *
    rw [hU, hV]

variable {G : Type*} [Group G]

theorem rowColumnSize_outer_left (a : reducedGroupAlgebra G)
    (U : CoarseTensor (reducedGroupAlgebra G)) :
    rowColumnSize G (coarseLeft _ a U) ≤ ‖a‖ * rowColumnSize G U := by
  have hL := norm_mul_le (reducedInclusionCLM G a) (creationTensor G U)
  have hR := norm_mul_le (reducedInclusionCLM G a) (annihilationTensor G U)
  rw [reducedInclusionCLM_norm] at hL hR
  simpa only [rowColumnSize, creationTensor, annihilationTensor,
    coarseSandwich_outer_left, mul_add] using add_le_add hL hR

theorem rowColumnSize_outer_right (b : reducedGroupAlgebra G)
    (U : CoarseTensor (reducedGroupAlgebra G)) :
    rowColumnSize G (coarseRight _ U b) ≤ rowColumnSize G U * ‖b‖ := by
  have hL := norm_mul_le (creationTensor G U) (reducedInclusionCLM G b)
  have hR := norm_mul_le (annihilationTensor G U) (reducedInclusionCLM G b)
  rw [reducedInclusionCLM_norm] at hL hR
  simpa only [rowColumnSize, creationTensor, annihilationTensor,
    coarseSandwich_outer_right, add_mul] using add_le_add hL hR

theorem rowColumnSize_outer (a b : reducedGroupAlgebra G)
    (U : CoarseTensor (reducedGroupAlgebra G)) :
    rowColumnSize G (coarseLeft _ a (coarseRight _ U b)) ≤
      ‖a‖ * rowColumnSize G U * ‖b‖ := by
  calc
    _ ≤ ‖a‖ * rowColumnSize G (coarseRight _ U b) := rowColumnSize_outer_left _ _
    _ ≤ ‖a‖ * (rowColumnSize G U * ‖b‖) :=
      mul_le_mul_of_nonneg_left (rowColumnSize_outer_right _ _) (norm_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

theorem annihilationTensor_dagger (U : CoarseTensor (reducedGroupAlgebra G)) :
    annihilationTensor G (coarseDagger _ U) = star (creationTensor G U) := by
  have h := coarseSandwich_dagger (reducedInclusionAmbient G) (creation G) U
  exact h

theorem rowColumnSize_dagger (U : CoarseTensor (reducedGroupAlgebra G)) :
    rowColumnSize G (coarseDagger _ U) = rowColumnSize G U := by
  rw [rowColumnSize, creationTensor_dagger, annihilationTensor_dagger,
    norm_star (annihilationTensor G U), norm_star (creationTensor G U), add_comm]
  rfl

end CStarAbsorption
