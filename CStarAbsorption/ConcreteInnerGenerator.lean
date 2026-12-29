import CStarAbsorption.ConcreteLocalImplementation
import CStarAbsorption.SandwichDerivation

/-! # Coarse inner data gives the concrete commutator generator -/
namespace CStarAbsorption
open Complementation
variable (G : Type) [Group G]
variable {A : Type} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
variable (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G)

noncomputable def concreteInnerGenerator (Q : CoarseTensor A) : extensionAlgebra G :=
  coarseSandwich ((reducedInclusion G).comp ρ) (concreteSemicircular G) Q

theorem concreteInnerGenerator_skew (Q : CoarseTensor A) (hQ : coarseDagger A Q = -Q) :
    star (concreteInnerGenerator G ρ Q) = -concreteInnerGenerator G ρ Q :=
  coarseSandwich_skew ((reducedInclusion G).comp ρ) (concreteSemicircular G)
    (concreteSemicircular_star G) Q hQ

theorem concreteCoreDerivation_inner (δ : CoarseDerivation A) (ξ : A)
    (hreal : coarseDerivationIsReal A δ)
    (hconj : IsCoarseConjugateVariable A ((canonicalTrace G).toLinearMap.comp ρ.toLinearMap) δ ξ)
    (Q : CoarseTensor A) (a : A)
    (ha : δ.toLinearMap a = coarseRight A Q a - coarseLeft A a Q) :
    concreteCoreIsometry G ρ (concreteCoreDerivation G ρ δ ξ hreal hconj
      (concreteCoreEvaluation G ρ (extensionCoefficient A a))) =
      concreteInnerGenerator G ρ Q * reducedInclusion G (ρ a) -
        reducedInclusion G (ρ a) * concreteInnerGenerator G ρ Q := by
  change (concreteCoreDerivation G ρ δ ξ hreal hconj
    (concreteCoreEvaluation G ρ (extensionCoefficient A a)) : extensionAlgebra G) = _
  rw [concreteCoreDerivation_coefficient]
  exact sandwichDerivation_inner ((reducedInclusion G).comp ρ) (concreteSemicircular G) δ Q a ha

end CStarAbsorption
