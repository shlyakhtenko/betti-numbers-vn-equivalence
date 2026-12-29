import CStarAbsorption.ConcreteDerivationCAAP
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Relative norm-CAAP from arbitrarily small derivation data -/
namespace CStarAbsorption
open Complementation Filter MulOpposite
open scoped Topology TensorProduct
variable (G : Type) [Group G]
variable {A : Type} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

set_option maxHeartbeats 800000 in
theorem concreteAbsorptionCriterion
    (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) (hρ : DenseRange ρ)
    (E : StarSubalgebra ℂ A) (s : Set A) (hs : s.Finite)
    (hgen : StarAlgebra.adjoin ℂ ((E : Set A) ∪ s) = ⊤)
    (hdata : ∀ ε : ℝ, 0 < ε → ∃ δ : CoarseDerivation A, ∃ ξ : A,
      coarseDerivationIsReal A δ ∧
      IsCoarseConjugateVariable A ((canonicalTrace G).toLinearMap.comp ρ.toLinearMap) δ ξ ∧
      (∀ a ∈ E, δ.toLinearMap a = 0) ∧
      (∀ a ∈ s, rowColumnSize G (coarseTensorMap ρ.toLinearMap (δ.toLinearMap a)) < ε) ∧
      rowColumnSize G (coarseTensorMap ρ.toLinearMap
        (δ.toLinearMap ξ - (1 : A) ⊗ₜ[ℂ] op (1 : A))) < ε) :
    RelativeNormCAAP (extensionState G) (concreteCoefficientAlgebra G)
      (representedCoefficientClosure G ρ E) := by
  choose δ ξ hreal hconj hfixed hsmall herror using
    (fun n : ℕ => hdata (1 / ((n : ℝ) + 1)) (by positivity))
  apply concreteNormCAAP_of_small_derivation_family G ρ hρ E s hs hgen atTop δ ξ
    hreal hconj hfixed
  · intro a ha
    exact squeeze_zero (fun n => rowColumnSize_nonneg G _) (fun n => (hsmall n a ha).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  · exact squeeze_zero (fun n => rowColumnSize_nonneg G _) (fun n => (herror n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat

set_option maxHeartbeats 800000 in
theorem concreteAbsorptionCriterion_withImplementation
    (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) (hρ : DenseRange ρ)
    (E J : StarSubalgebra ℂ A) (s : Set A) (hs : s.Finite)
    (hgen : StarAlgebra.adjoin ℂ ((E : Set A) ∪ s) = ⊤)
    (hdata : ∀ ε : ℝ, 0 < ε → ∃ δ : CoarseDerivation A, ∃ ξ : A, ∃ Θ : CoarseTensor A,
      coarseDerivationIsReal A δ ∧
      IsCoarseConjugateVariable A ((canonicalTrace G).toLinearMap.comp ρ.toLinearMap) δ ξ ∧
      (∀ a ∈ E, δ.toLinearMap a = 0) ∧
      (∀ a ∈ s, rowColumnSize G (coarseTensorMap ρ.toLinearMap (δ.toLinearMap a)) < ε) ∧
      rowColumnSize G (coarseTensorMap ρ.toLinearMap
        (δ.toLinearMap ξ - (1 : A) ⊗ₜ[ℂ] op (1 : A))) < ε ∧
      coarseDagger A Θ = -Θ ∧
      (∀ a ∈ J, δ.toLinearMap a = coarseRight A Θ a - coarseLeft A a Θ) ∧
      rowColumnSize G (coarseTensorMap ρ.toLinearMap Θ) < ε) :
    RelativeNormCAAPWithImplementation (extensionState G) (concreteCoefficientAlgebra G)
      (representedCoefficientClosure G ρ E) (representedCoefficientClosure G ρ J) := by
  choose δ ξ Θ hreal hconj hfixed hsmall herror hΘ hinner hΘsmall using
    (fun n : ℕ => hdata (1 / ((n : ℝ) + 1)) (by positivity))
  refine concreteNormCAAPWithImplementation_of_small_derivation_family G ρ hρ E s hs hgen
    atTop δ ξ hreal hconj hfixed ?_ ?_ J Θ hΘ hinner ?_
  · intro a ha
    exact squeeze_zero (fun n => rowColumnSize_nonneg G _) (fun n => (hsmall n a ha).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  · exact squeeze_zero (fun n => rowColumnSize_nonneg G _) (fun n => (herror n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  · exact squeeze_zero (fun n => rowColumnSize_nonneg G _) (fun n => (hΘsmall n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat

end CStarAbsorption
