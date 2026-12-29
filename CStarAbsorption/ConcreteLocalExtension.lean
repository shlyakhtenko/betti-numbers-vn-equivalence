import CStarAbsorption.DenseStarHomExtension
import CStarAbsorption.ConcreteMomentNorm
import CStarAbsorption.ConcreteCoreDensity

/-! # Concrete local maps on the complete extension algebra -/
namespace CStarAbsorption
open Complementation

variable (G : Type) [Group G]
variable {A : Type} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
variable (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) (δ : CoarseDerivation A) (ξ : A)
  (hreal : coarseDerivationIsReal A δ)
  (hconj : IsCoarseConjugateVariable A ((canonicalTrace G).toLinearMap.comp ρ.toLinearMap) δ ξ)

variable (hρ : DenseRange ρ)

noncomputable def concreteLocalExtension (t : ℝ)
    (h : ∀ a, Summable (fun j => ‖((t : ℂ) ^ j / (j.factorial : ℂ)) •
      (concreteCoreDerivation G ρ δ ξ hreal hconj : _ → _)^[j] a‖)) :
    extensionAlgebra G →⋆ₐ[ℂ] extensionAlgebra G :=
  denseStarHomExtension (concreteExtensionEvaluation G ρ).range
    (concreteCore_inclusion_dense G ρ hρ) (concreteCoreLocalHom G ρ δ ξ hreal hconj t h)
    (concreteCoreLocalHom_isometry G ρ δ ξ hreal hconj t h)

theorem concreteLocalExtension_apply (t : ℝ)
    (h : ∀ a, Summable (fun j => ‖((t : ℂ) ^ j / (j.factorial : ℂ)) •
      (concreteCoreDerivation G ρ δ ξ hreal hconj : _ → _)^[j] a‖)) (a : ConcreteExtensionCore G ρ) :
    concreteLocalExtension G ρ δ ξ hreal hconj hρ t h a =
      concreteCoreLocalHom G ρ δ ξ hreal hconj t h a :=
  denseStarHomExtensionCLM_apply _ (concreteCore_inclusion_dense G ρ hρ) _ _ a

theorem concreteLocalExtension_isometry (t : ℝ)
    (h : ∀ a, Summable (fun j => ‖((t : ℂ) ^ j / (j.factorial : ℂ)) •
      (concreteCoreDerivation G ρ δ ξ hreal hconj : _ → _)^[j] a‖)) :
    Isometry (concreteLocalExtension G ρ δ ξ hreal hconj hρ t h) :=
  denseStarHomExtension_isometry _ (concreteCore_inclusion_dense G ρ hρ) _ _

theorem concreteLocalExtension_trace (t : ℝ)
    (h : ∀ a, Summable (fun j => ‖((t : ℂ) ^ j / (j.factorial : ℂ)) •
      (concreteCoreDerivation G ρ δ ξ hreal hconj : _ → _)^[j] a‖)) (a : extensionAlgebra G) :
    extensionState G (concreteLocalExtension G ρ δ ξ hreal hconj hρ t h a) =
      extensionState G a :=
  denseStarHomExtension_trace _ (concreteCore_inclusion_dense G ρ hρ) _ _
    (extensionState G) (extensionState G)
    (concreteCoreLocalHom_trace G ρ δ ξ hreal hconj t h) a

end CStarAbsorption
