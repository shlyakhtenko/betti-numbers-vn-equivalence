import CStarAbsorption.ConcreteLocalExtension
import CStarAbsorption.SeriesComposition

/-! # Local composition on the concrete complete algebra -/
namespace CStarAbsorption
open Complementation

variable (G : Type) [Group G]
variable {A : Type} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
variable (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) (δ : CoarseDerivation A) (ξ : A)
  (hreal : coarseDerivationIsReal A δ)
  (hconj : IsCoarseConjugateVariable A ((canonicalTrace G).toLinearMap.comp ρ.toLinearMap) δ ξ)

variable (hρ : DenseRange ρ)

theorem concreteLocalExtension_comp (s t : ℝ)
    (hs : ∀ a, Summable (fun j => ‖(((s : ℝ) : ℂ) ^ j / (j.factorial : ℂ)) •
      (concreteCoreDerivation G ρ δ ξ hreal hconj : _ → _)^[j] a‖))
    (ht : ∀ a, Summable (fun j => ‖(((t : ℝ) : ℂ) ^ j / (j.factorial : ℂ)) •
      (concreteCoreDerivation G ρ δ ξ hreal hconj : _ → _)^[j] a‖))
    (hst : ∀ a, Summable (fun j => ‖(((s + t : ℝ) : ℂ) ^ j / (j.factorial : ℂ)) •
      (concreteCoreDerivation G ρ δ ξ hreal hconj : _ → _)^[j] a‖))
    (hr : ∀ a, Summable (fun n => (|s| + |t|) ^ n / (n.factorial : ℝ) *
      ‖((concreteCoreDerivation G ρ δ ξ hreal hconj) ^ n) a‖))
    (a : extensionAlgebra G) :
    concreteLocalExtension G ρ δ ξ hreal hconj hρ t ht
      (concreteLocalExtension G ρ δ ξ hreal hconj hρ s hs a) =
        concreteLocalExtension G ρ δ ξ hreal hconj hρ (s + t) hst a := by
  let F : extensionAlgebra G →L[ℂ] extensionAlgebra G :=
    { (concreteLocalExtension G ρ δ ξ hreal hconj hρ t ht).toLinearMap with
      cont := (concreteLocalExtension_isometry G ρ δ ξ hreal hconj hρ t ht).continuous }
  refine (concreteCore_inclusion_dense G ρ hρ).induction_on a ?_ ?_
  · exact isClosed_eq
      (F.continuous.comp (concreteLocalExtension_isometry G ρ δ ξ hreal hconj hρ s hs).continuous)
      (concreteLocalExtension_isometry G ρ δ ξ hreal hconj hρ (s + t) hst).continuous
  · intro b
    change F (concreteLocalExtension G ρ δ ξ hreal hconj hρ s hs (b : extensionAlgebra G)) =
      concreteLocalExtension G ρ δ ξ hreal hconj hρ (s + t) hst (b : extensionAlgebra G)
    rw [concreteLocalExtension_apply, concreteLocalExtension_apply]
    change F (ambientDerivationSeries (concreteCoreDerivation G ρ δ ξ hreal hconj) (concreteCoreIsometry G ρ) (s : ℂ) b) =
      ambientDerivationSeries (concreteCoreDerivation G ρ δ ξ hreal hconj) (concreteCoreIsometry G ρ) ((s + t : ℝ) : ℂ) b
    refine Eq.trans ?_ (congrArg
      (fun z => ambientDerivationSeries (concreteCoreDerivation G ρ δ ξ hreal hconj)
        (concreteCoreIsometry G ρ) z b) (Complex.ofReal_add s t).symm)
    apply ambientDerivationSeries_comp (concreteCoreDerivation G ρ δ ξ hreal hconj) (concreteCoreIsometry G ρ) F (t : ℂ) (s : ℂ) _ b (hs b)
    · simpa only [Complex.norm_real, Real.norm_eq_abs] using hr b
    · intro c
      exact concreteLocalExtension_apply G ρ δ ξ hreal hconj hρ t ht c

end CStarAbsorption
