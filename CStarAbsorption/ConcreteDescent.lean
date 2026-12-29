import CStarAbsorption.ConcreteDivergence
import CStarAbsorption.DivergenceDescent

/-! # The descended derivation on the concrete algebraic range -/
namespace CStarAbsorption

variable (G : Type) [Group G]
variable {A : Type} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

abbrev ConcreteExtensionCore (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) : Type :=
  (concreteExtensionEvaluation G ρ).range

noncomputable def concreteCoreEvaluation (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) :
    AlgebraicExtension A →⋆ₐ[ℂ] ConcreteExtensionCore G ρ :=
  (concreteExtensionEvaluation G ρ).rangeRestrict

theorem concreteCoreEvaluation_surjective (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) :
    Function.Surjective (concreteCoreEvaluation G ρ) := by
  intro x
  obtain ⟨a, ha⟩ := x.property
  exact ⟨a, Subtype.ext ha⟩

noncomputable def concreteCoreTrace (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) :
    ConcreteExtensionCore G ρ →ₗ[ℂ] ℂ :=
  (extensionState G).toLinearMap.comp (concreteExtensionEvaluation G ρ).range.subtype.toLinearMap

theorem concreteCoreTrace_faithful (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G)
    (x : ConcreteExtensionCore G ρ) (hx : concreteCoreTrace G ρ (star x * x) = 0) : x = 0 := by
  apply Subtype.ext
  exact (extensionState_faithful (x : extensionAlgebra G)).mp hx

variable (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) (δ : CoarseDerivation A) (ξ : A)
  (hreal : coarseDerivationIsReal A δ)
  (hconj : IsCoarseConjugateVariable A ((canonicalTrace G).toLinearMap.comp ρ.toLinearMap) δ ξ)
include hreal hconj

theorem concreteCore_kernel_invariant (a : AlgebraicExtension A)
    (ha : concreteCoreEvaluation G ρ a = 0) :
    concreteCoreEvaluation G ρ (extensionDerivation A δ ξ a) = 0 :=
  divergence_kernel_invariant (concreteCoreEvaluation G ρ) (concreteCoreTrace G ρ)
    (concreteCoreTrace_faithful G ρ) (extensionDerivation A δ ξ)
    (extensionDerivation_leibniz A δ ξ) (extensionDerivation_star A δ ξ hreal hconj.1)
    (concreteExtension_zero_divergence G ρ δ ξ hconj) a ha

noncomputable def concreteCoreDerivation :
    ConcreteExtensionCore G ρ →ₗ[ℂ] ConcreteExtensionCore G ρ :=
  representedDescent (concreteCoreEvaluation G ρ) (concreteCoreEvaluation_surjective G ρ)
    (extensionDerivation A δ ξ) (concreteCore_kernel_invariant G ρ δ ξ hreal hconj)

theorem concreteCoreDerivation_apply (a : AlgebraicExtension A) :
    concreteCoreDerivation G ρ δ ξ hreal hconj (concreteCoreEvaluation G ρ a) =
      concreteCoreEvaluation G ρ (extensionDerivation A δ ξ a) :=
  representedDescent_apply (concreteCoreEvaluation G ρ) (concreteCoreEvaluation_surjective G ρ)
    (extensionDerivation A δ ξ) (concreteCore_kernel_invariant G ρ δ ξ hreal hconj) a

theorem concreteCoreDerivation_leibniz (x y : ConcreteExtensionCore G ρ) :
    concreteCoreDerivation G ρ δ ξ hreal hconj (x * y) =
      x * concreteCoreDerivation G ρ δ ξ hreal hconj y +
        concreteCoreDerivation G ρ δ ξ hreal hconj x * y :=
  representedDescent_leibniz (concreteCoreEvaluation G ρ) (concreteCoreEvaluation_surjective G ρ)
    (extensionDerivation A δ ξ) (concreteCore_kernel_invariant G ρ δ ξ hreal hconj)
    (extensionDerivation_leibniz A δ ξ) x y

theorem concreteCoreDerivation_star (x : ConcreteExtensionCore G ρ) :
    concreteCoreDerivation G ρ δ ξ hreal hconj (star x) =
      star (concreteCoreDerivation G ρ δ ξ hreal hconj x) :=
  representedDescent_star (concreteCoreEvaluation G ρ) (concreteCoreEvaluation_surjective G ρ)
    (extensionDerivation A δ ξ) (concreteCore_kernel_invariant G ρ δ ξ hreal hconj)
    (extensionDerivation_star A δ ξ hreal hconj.1) x

theorem concreteCoreDerivation_divergence (x : ConcreteExtensionCore G ρ) :
    concreteCoreTrace G ρ (concreteCoreDerivation G ρ δ ξ hreal hconj x) = 0 :=
  representedDescent_divergence (concreteCoreEvaluation G ρ) (concreteCoreEvaluation_surjective G ρ)
    (extensionDerivation A δ ξ) (concreteCore_kernel_invariant G ρ δ ξ hreal hconj)
    (concreteCoreTrace G ρ) (concreteExtension_zero_divergence G ρ δ ξ hconj) x

theorem concreteCoreDerivation_unique (E : ConcreteExtensionCore G ρ →ₗ[ℂ] ConcreteExtensionCore G ρ)
    (hE : ∀ a, E (concreteCoreEvaluation G ρ a) =
      concreteCoreEvaluation G ρ (extensionDerivation A δ ξ a)) :
    E = concreteCoreDerivation G ρ δ ξ hreal hconj :=
  representedDescent_unique (concreteCoreEvaluation G ρ) (concreteCoreEvaluation_surjective G ρ)
    (extensionDerivation A δ ξ) (concreteCore_kernel_invariant G ρ δ ξ hreal hconj) E hE

theorem concreteCoreDerivation_coefficient (a : A) :
    (concreteCoreDerivation G ρ δ ξ hreal hconj
      (concreteCoreEvaluation G ρ (extensionCoefficient A a)) : extensionAlgebra G) =
      coarseSandwich ((reducedInclusion G).comp ρ) (concreteSemicircular G) (δ.toLinearMap a) := by
  rw [concreteCoreDerivation_apply]
  exact extensionEvaluation_derivation_coefficient ((reducedInclusion G).comp ρ)
    (concreteSemicircular G) (concreteSemicircular_star G) δ ξ a

theorem concreteCoreDerivation_variable :
    (concreteCoreDerivation G ρ δ ξ hreal hconj
      (concreteCoreEvaluation G ρ (extensionVariable A)) : extensionAlgebra G) =
      -reducedInclusion G (ρ ξ) := by
  rw [concreteCoreDerivation_apply]
  exact extensionEvaluation_derivation_variable ((reducedInclusion G).comp ρ)
    (concreteSemicircular G) (concreteSemicircular_star G) δ ξ

end CStarAbsorption
