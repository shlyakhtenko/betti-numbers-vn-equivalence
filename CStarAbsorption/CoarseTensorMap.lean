import CStarAbsorption.CoarseSandwich

/-! # Transport of coarse tensors along coefficient representations -/
namespace CStarAbsorption
open scoped TensorProduct
open MulOpposite
variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]

noncomputable def coarseTensorMap (ρ : A →ₗ[ℂ] B) : CoarseTensor A →ₗ[ℂ] CoarseTensor B :=
  TensorProduct.map ρ ((opLinearEquiv ℂ).toLinearMap.comp
    (ρ.comp (opLinearEquiv ℂ).symm.toLinearMap))

theorem coarseTensorMap_tmul (ρ : A →ₗ[ℂ] B) (a b : A) :
    coarseTensorMap ρ (a ⊗ₜ[ℂ] op b) = ρ a ⊗ₜ[ℂ] op (ρ b) := by
  simp [coarseTensorMap]

end CStarAbsorption
