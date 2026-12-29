import CStarAbsorption.ConcreteFlowEstimates
import CStarAbsorption.SkewMultiplicationODE

/-! # Local unitary evolution driven by the actual global flow -/
namespace CStarAbsorption
open Complementation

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

theorem concreteFlow_local_unitary_exists (H : extensionAlgebra G) (hH : star H = -H) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ U : ℝ → extensionAlgebra G, U 0 = 1 ∧
      ∀ t ∈ Set.Ioo (-ε) ε,
        HasDerivAt U (concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t H * U t) t ∧
        star (U t) * U t = 1 ∧ U t * star (U t) = 1 ∧ ‖U t - 1‖ ≤ |t| * ‖H‖ := by
  letI := listHilbert_nontrivial G
  apply skewMultiplicationODE_local_unitary_exists
    (fun t => concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t H)
    (concreteGlobalMap_continuous G ρ δ ξ hreal hconj hρ r hsum hr H) ‖H‖₊
  · intro t
    exact (concreteGlobalMap_norm G ρ δ ξ hreal hconj hρ r hsum hr t H).le
  · intro t
    rw [← map_star, hH, map_neg]

end CStarAbsorption
