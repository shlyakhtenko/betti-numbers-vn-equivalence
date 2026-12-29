import CStarAbsorption.ConcreteLocalHom
import CStarAbsorption.RelativeAnalyticRadius

/-! # Common radius over an arbitrary fixed coefficient algebra -/
namespace CStarAbsorption
open Complementation

variable (G : Type) [Group G]
variable {A : Type} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
variable (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) (δ : CoarseDerivation A) (ξ : A)
  (hreal : coarseDerivationIsReal A δ)
  (hconj : IsCoarseConjugateVariable A ((canonicalTrace G).toLinearMap.comp ρ.toLinearMap) δ ξ)

theorem concreteCoreDerivation_relative_commonRadius (E s : Set A) (hs : s.Finite)
    (hgen : StarAlgebra.adjoin ℂ (E ∪ s) = ⊤)
    (hfixed : ∀ a ∈ E, δ.toLinearMap a = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : ConcreteExtensionCore G ρ, ∀ z : ℂ, ‖z‖ < r →
      Summable (fun j => ‖(z ^ j / (j.factorial : ℂ)) •
        (concreteCoreDerivation G ρ δ ξ hreal hconj : _ → _)^[j] a‖) := by
  letI := listHilbert_nontrivial G
  let f : A → ConcreteExtensionCore G ρ := fun a =>
    concreteCoreEvaluation G ρ (extensionCoefficient A a)
  have hg : StarAlgebra.adjoin ℂ (f '' E ∪
      (f '' s ∪ {concreteCoreEvaluation G ρ (extensionVariable A)})) = ⊤ := by
    simpa only [Set.image_union, Set.union_assoc] using
      concreteCore_star_generators G ρ (E ∪ s) hgen
  apply relativeStarGenerated_derivation_normSeries
    (f '' E) (f '' s ∪ {concreteCoreEvaluation G ρ (extensionVariable A)})
    ((hs.image f).union (Set.finite_singleton _)) hg
    (concreteCoreDerivation G ρ δ ξ hreal hconj)
    (concreteCoreDerivation_leibniz G ρ δ ξ hreal hconj)
    (concreteCoreDerivation_star G ρ δ ξ hreal hconj)
  rintro b ⟨a, ha, rfl⟩
  apply Subtype.ext
  change (concreteCoreDerivation G ρ δ ξ hreal hconj
    (concreteCoreEvaluation G ρ (extensionCoefficient A a)) : extensionAlgebra G) = 0
  rw [concreteCoreDerivation_coefficient, hfixed a ha, map_zero]

end CStarAbsorption
