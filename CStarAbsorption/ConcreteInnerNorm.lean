import CStarAbsorption.ConcreteInnerGenerator
import CStarAbsorption.CoarseTensorMap

/-! # Row-column bound for the actual inner generator -/
namespace CStarAbsorption
open Complementation MulOpposite
open scoped TensorProduct
variable (G : Type) [Group G]
variable {A : Type} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
variable (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G)

omit [StarModule ℂ A] in
theorem concreteInnerGenerator_ambient (Q : CoarseTensor A) :
    (concreteInnerGenerator G ρ Q : ListHilbert G →L[ℂ] ListHilbert G) =
      gaussianTensor G (coarseTensorMap ρ.toLinearMap Q) := by
  induction Q using TensorProduct.induction_on with
  | zero => simp [concreteInnerGenerator]
  | tmul a b =>
    change (coarseSandwich ((reducedInclusion G).comp ρ) (concreteSemicircular G)
      (a ⊗ₜ[ℂ] op (unop b)) : ListHilbert G →L[ℂ] ListHilbert G) =
        gaussianTensor G (coarseTensorMap ρ.toLinearMap (a ⊗ₜ[ℂ] op (unop b)))
    rw [coarseSandwich_tmul, coarseTensorMap_tmul]
    rfl
  | add Q V hQ hV =>
    simpa only [concreteInnerGenerator, map_add] using congrArg₂ (· + ·) hQ hV

theorem concreteInnerGenerator_norm_le (Q : CoarseTensor A) :
    ‖concreteInnerGenerator G ρ Q‖ ≤ rowColumnSize G (coarseTensorMap ρ.toLinearMap Q) := by
  change ‖(concreteInnerGenerator G ρ Q : ListHilbert G →L[ℂ] ListHilbert G)‖ ≤ _
  rw [concreteInnerGenerator_ambient]
  exact gaussianTensor_norm_le G _

end CStarAbsorption
