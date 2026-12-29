import CStarAbsorption.ExtensionEvaluation
import CStarAbsorption.VacuumTrace

/-! # The concrete state on the algebraic extension -/
namespace CStarAbsorption

variable (G : Type) [Group G]

noncomputable def concreteSemicircular : extensionAlgebra G :=
  ⟨semicircularOperator G,
    (modelPolynomialAlgebra G).le_topologicalClosure (semicircular_mem_modelPolynomialAlgebra G)⟩

theorem concreteSemicircular_star : star (concreteSemicircular G) = concreteSemicircular G := by
  apply Subtype.ext
  exact semicircularOperator_selfadjoint G

variable {A : Type} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

noncomputable def concreteExtensionEvaluation (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) :
    AlgebraicExtension A →⋆ₐ[ℂ] extensionAlgebra G :=
  extensionEvaluation ((reducedInclusion G).comp ρ) (concreteSemicircular G)
    (concreteSemicircular_star G)

noncomputable def concreteExtensionFunctional (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) :
    AlgebraicExtension A →ₗ[ℂ] ℂ :=
  (extensionState G).toLinearMap.comp (concreteExtensionEvaluation G ρ).toLinearMap

theorem concreteExtensionEvaluation_coefficient (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) (a : A) :
    concreteExtensionEvaluation G ρ (extensionCoefficient A a) = reducedInclusion G (ρ a) :=
  extensionEvaluation_coefficient _ _ _ a

theorem concreteExtensionEvaluation_variable (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) :
    concreteExtensionEvaluation G ρ (extensionVariable A) = concreteSemicircular G :=
  extensionEvaluation_variable _ _ _

theorem concreteExtensionFunctional_coefficient (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) (a : A) :
    concreteExtensionFunctional G ρ (extensionCoefficient A a) = canonicalTrace G (ρ a) := by
  change extensionState G (concreteExtensionEvaluation G ρ (extensionCoefficient A a)) = _
  rw [concreteExtensionEvaluation_coefficient, extensionState_inclusion]

theorem concreteExtensionFunctional_one (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) :
    concreteExtensionFunctional G ρ 1 = 1 := by
  change extensionState G (concreteExtensionEvaluation G ρ 1) = 1
  rw [map_one, extensionState_one]

theorem concreteExtensionFunctional_tracial (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G)
    (a b : AlgebraicExtension A) :
    concreteExtensionFunctional G ρ (a * b) = concreteExtensionFunctional G ρ (b * a) := by
  change extensionState G (concreteExtensionEvaluation G ρ (a * b)) =
    extensionState G (concreteExtensionEvaluation G ρ (b * a))
  rw [map_mul (concreteExtensionEvaluation G ρ) a b,
    map_mul (concreteExtensionEvaluation G ρ) b a, extensionState_tracial]

theorem concreteExtensionFunctional_square_zero (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G)
    (a : AlgebraicExtension A) :
    concreteExtensionFunctional G ρ (star a * a) = 0 ↔ concreteExtensionEvaluation G ρ a = 0 := by
  change extensionState G (concreteExtensionEvaluation G ρ (star a * a)) = 0 ↔ _
  rw [map_mul (concreteExtensionEvaluation G ρ),
    map_star (concreteExtensionEvaluation G ρ), extensionState_faithful]

theorem concreteExtensionDivergence_cyclic (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G)
    (δ : CoarseDerivation A) (ξ : A) (a b : AlgebraicExtension A) :
    concreteExtensionFunctional G ρ (extensionDerivation A δ ξ (a * b)) =
      concreteExtensionFunctional G ρ (extensionDerivation A δ ξ (b * a)) :=
  extensionDivergence_cyclic (concreteExtensionFunctional G ρ)
    (concreteExtensionFunctional_tracial G ρ) δ ξ a b

end CStarAbsorption
