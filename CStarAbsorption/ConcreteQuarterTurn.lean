import CStarAbsorption.ConcreteInnerNorm
import CStarAbsorption.QuarterTurnEstimate

/-! # Sharp quarter-turn estimates for the concrete flow -/
namespace CStarAbsorption
open Complementation MulOpposite
open scoped TensorProduct

variable (G : Type) [Group G]
variable {A : Type} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
variable (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) (δ : CoarseDerivation A) (ξ : A)
  (hreal : coarseDerivationIsReal A δ)
  (hconj : IsCoarseConjugateVariable A ((canonicalTrace G).toLinearMap.comp ρ.toLinearMap) δ ξ)

variable (hρ : DenseRange ρ)

variable (r : ℝ)
variable (hsum : ∀ a : ConcreteExtensionCore G ρ, ∀ z : ℂ, ‖z‖ < r →
  Summable (fun j => ‖(z ^ j / (j.factorial : ℂ)) •
    (concreteCoreDerivation G ρ δ ξ hreal hconj : _ → _)^[j] a‖))

variable (hr : 0 < r)

theorem concreteGlobalMap_quarterTurn (a b : ConcreteExtensionCore G ρ)
    (hb : concreteCoreDerivation G ρ δ ξ hreal hconj b = -a) :
    ‖concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr (Real.pi / 2) a -
      (b : extensionAlgebra G)‖ ≤
      ‖concreteCoreIsometry G ρ (concreteCoreDerivation G ρ δ ξ hreal hconj a) -
        (b : extensionAlgebra G)‖ := by
  let e := concreteCoreIsometry G ρ (concreteCoreDerivation G ρ δ ξ hreal hconj a) -
    (b : extensionAlgebra G)
  have h := quarterTurn_norm_estimate
    (fun t => concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t a)
    (fun t => concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t b)
    (fun t => concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t e)
    (concreteGlobalMap_continuous G ρ δ ξ hreal hconj hρ r hsum hr e) ‖e‖
    (fun t => (concreteGlobalMap_norm G ρ δ ξ hreal hconj hρ r hsum hr t e).le) ?_ ?_
  · have hz : concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr 0 b =
        (b : extensionAlgebra G) := congrArg
      (fun f : extensionAlgebra G →⋆ₐ[ℂ] extensionAlgebra G => f b)
      (concreteGlobalMap_zero G ρ δ ξ hreal hconj hρ r hsum hr)
    simpa only [hz] using h
  · intro t
    have hd := concreteGlobalMap_hasDerivAt G ρ δ ξ hreal hconj hρ r hsum hr a t
    convert hd using 1
    simp only [e, map_sub]
    abel
  · intro t
    simpa only [hb, map_neg] using
      concreteGlobalMap_hasDerivAt G ρ δ ξ hreal hconj hρ r hsum hr b t

theorem concreteCoreDerivation_variable_core :
    concreteCoreDerivation G ρ δ ξ hreal hconj
      (concreteCoreEvaluation G ρ (extensionVariable A)) =
        -concreteCoreEvaluation G ρ (extensionCoefficient A ξ) := by
  apply Subtype.ext
  change (concreteCoreDerivation G ρ δ ξ hreal hconj
    (concreteCoreEvaluation G ρ (extensionVariable A)) : extensionAlgebra G) =
      -concreteExtensionEvaluation G ρ (extensionCoefficient A ξ)
  rw [concreteCoreDerivation_variable, concreteExtensionEvaluation_coefficient]

theorem concreteConjugateError_norm_le :
    ‖concreteCoreIsometry G ρ (concreteCoreDerivation G ρ δ ξ hreal hconj
        (concreteCoreEvaluation G ρ (extensionCoefficient A ξ))) -
      concreteSemicircular G‖ ≤
      rowColumnSize G (coarseTensorMap ρ.toLinearMap
        (δ.toLinearMap ξ - (1 : A) ⊗ₜ[ℂ] op (1 : A))) := by
  have he : concreteCoreIsometry G ρ (concreteCoreDerivation G ρ δ ξ hreal hconj
        (concreteCoreEvaluation G ρ (extensionCoefficient A ξ))) - concreteSemicircular G =
      concreteInnerGenerator G ρ (δ.toLinearMap ξ - (1 : A) ⊗ₜ[ℂ] op (1 : A)) := by
    change (concreteCoreDerivation G ρ δ ξ hreal hconj
      (concreteCoreEvaluation G ρ (extensionCoefficient A ξ)) : extensionAlgebra G) - _ = _
    rw [concreteCoreDerivation_coefficient, concreteInnerGenerator, map_sub,
      coarseSandwich_tmul, map_one, one_mul, mul_one]
  rw [he]
  exact concreteInnerGenerator_norm_le G ρ _

set_option maxHeartbeats 800000 in
theorem concreteGlobalMap_conjugate_quarterTurn :
    ‖concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr (Real.pi / 2)
        (reducedInclusion G (ρ ξ)) - concreteSemicircular G‖ ≤
      rowColumnSize G (coarseTensorMap ρ.toLinearMap
        (δ.toLinearMap ξ - (1 : A) ⊗ₜ[ℂ] op (1 : A))) := by
  have h := concreteGlobalMap_quarterTurn G ρ δ ξ hreal hconj hρ r hsum hr
    (concreteCoreEvaluation G ρ (extensionCoefficient A ξ))
    (concreteCoreEvaluation G ρ (extensionVariable A))
    (concreteCoreDerivation_variable_core G ρ δ ξ hreal hconj)
  have hc : (concreteCoreEvaluation G ρ (extensionCoefficient A ξ) : extensionAlgebra G) =
      reducedInclusion G (ρ ξ) := concreteExtensionEvaluation_coefficient G ρ ξ
  have hv : (concreteCoreEvaluation G ρ (extensionVariable A) : extensionAlgebra G) =
      concreteSemicircular G := concreteExtensionEvaluation_variable G ρ
  rw [hc, hv] at h
  exact h.trans (concreteConjugateError_norm_le G ρ δ ξ hreal hconj)

theorem concreteGlobalMap_coefficient_displacement (a : A) (t : ℝ) :
    ‖concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t (reducedInclusion G (ρ a)) -
      reducedInclusion G (ρ a)‖ ≤ |t| * rowColumnSize G (coarseTensorMap ρ.toLinearMap (δ.toLinearMap a)) := by
  have h := concreteGlobalMap_displacement G ρ δ ξ hreal hconj hρ r hsum hr
    (concreteCoreEvaluation G ρ (extensionCoefficient A a)) t
  have hc : (concreteCoreEvaluation G ρ (extensionCoefficient A a) : extensionAlgebra G) =
      reducedInclusion G (ρ a) := concreteExtensionEvaluation_coefficient G ρ a
  rw [hc] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg t)
  change ‖(concreteCoreDerivation G ρ δ ξ hreal hconj
    (concreteCoreEvaluation G ρ (extensionCoefficient A a)) : extensionAlgebra G)‖ ≤ _
  rw [concreteCoreDerivation_coefficient]
  exact concreteInnerGenerator_norm_le G ρ (δ.toLinearMap a)

end CStarAbsorption
