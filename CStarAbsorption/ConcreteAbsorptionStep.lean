import CStarAbsorption.ConcreteGlobalUnitaryCurve
import CStarAbsorption.ConcreteQuarterTurn
import CStarAbsorption.ConcreteRelativeRadius

/-! # Quantitative quarter-turn absorption step -/
namespace CStarAbsorption
open Complementation MulOpposite
open scoped TensorProduct

variable (G : Type) [Group G]
variable {A : Type} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
variable (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) (δ : CoarseDerivation A) (ξ : A)
  (hreal : coarseDerivationIsReal A δ)
  (hconj : IsCoarseConjugateVariable A ((canonicalTrace G).toLinearMap.comp ρ.toLinearMap) δ ξ)

variable (hρ : DenseRange ρ)

include hρ hreal hconj in
set_option maxHeartbeats 800000 in
theorem concreteAbsorptionStep_exists (E s : Set A) (hs : s.Finite)
    (hgen : StarAlgebra.adjoin ℂ (E ∪ s) = ⊤)
    (hfixed : ∀ a ∈ E, δ.toLinearMap a = 0) :
    ∃ α : extensionAlgebra G ≃⋆ₐ[ℂ] extensionAlgebra G,
      Isometry α ∧ (∀ a, extensionState G (α a) = extensionState G a) ∧
      Set.EqOn α id (closure ((fun a : A => reducedInclusion G (ρ a)) '' E)) ∧
      (∀ a : A, ‖α (reducedInclusion G (ρ a)) - reducedInclusion G (ρ a)‖ ≤
        (Real.pi / 2) * rowColumnSize G (coarseTensorMap ρ.toLinearMap (δ.toLinearMap a))) ∧
      ‖α (reducedInclusion G (ρ ξ)) - concreteSemicircular G‖ ≤
        rowColumnSize G (coarseTensorMap ρ.toLinearMap
          (δ.toLinearMap ξ - (1 : A) ⊗ₜ[ℂ] op (1 : A))) ∧
      ∀ (Q : CoarseTensor A), coarseDagger A Q = -Q → ∀ e : Set A,
        (∀ a ∈ e, δ.toLinearMap a = coarseRight A Q a - coarseLeft A a Q) →
        ∃ U : extensionAlgebra G, star U * U = 1 ∧ U * star U = 1 ∧
          ‖U - 1‖ ≤ (Real.pi / 2) * ‖concreteInnerGenerator G ρ Q‖ ∧
          ‖U - 1‖ ≤ (Real.pi / 2) * rowColumnSize G (coarseTensorMap ρ.toLinearMap Q) ∧
          Set.EqOn α (fun b => U * b * star U)
            (closure ((fun a : A => reducedInclusion G (ρ a)) '' e)) := by
  obtain ⟨r, hr, hsum⟩ :=
    concreteCoreDerivation_relative_commonRadius G ρ δ ξ hreal hconj E s hs hgen hfixed
  have ht : 0 ≤ Real.pi / 2 := by positivity
  refine ⟨concreteGlobalEquiv G ρ δ ξ hreal hconj hρ r hsum hr (Real.pi / 2),
    concreteGlobalMap_isometry G ρ δ ξ hreal hconj hρ r hsum hr (Real.pi / 2),
    concreteGlobalMap_trace G ρ δ ξ hreal hconj hρ r hsum hr (Real.pi / 2), ?_, ?_,
    concreteGlobalMap_conjugate_quarterTurn G ρ δ ξ hreal hconj hρ r hsum hr, ?_⟩
  · have he : Set.EqOn (concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr (Real.pi / 2)) id
        ((fun a : A => reducedInclusion G (ρ a)) '' E) := by
      rintro b ⟨a, ha, rfl⟩
      have hd : concreteCoreDerivation G ρ δ ξ hreal hconj
          (concreteCoreEvaluation G ρ (extensionCoefficient A a)) = 0 := by
        apply Subtype.ext
        change (concreteCoreDerivation G ρ δ ξ hreal hconj
          (concreteCoreEvaluation G ρ (extensionCoefficient A a)) : extensionAlgebra G) = 0
        rw [concreteCoreDerivation_coefficient, hfixed a ha, map_zero]
      have hc : (concreteCoreEvaluation G ρ (extensionCoefficient A a) : extensionAlgebra G) =
          reducedInclusion G (ρ a) := concreteExtensionEvaluation_coefficient G ρ a
      simpa only [hc] using concreteGlobalMap_fixed G ρ δ ξ hreal hconj hρ r hsum hr
        (concreteCoreEvaluation G ρ (extensionCoefficient A a)) hd (Real.pi / 2)
    exact he.closure
      (concreteGlobalMap_isometry G ρ δ ξ hreal hconj hρ r hsum hr (Real.pi / 2)).continuous
      continuous_id
  · intro a
    simpa only [abs_of_nonneg ht] using
      concreteGlobalMap_coefficient_displacement G ρ δ ξ hreal hconj hρ r hsum hr a (Real.pi / 2)
  · intro Q hQ e he
    obtain ⟨U, _, _, hU⟩ := concreteFlow_coarse_global_unitary_curve_exists
      G ρ δ ξ hreal hconj hρ r hsum hr Q hQ e he
    have h := hU (Real.pi / 2)
    refine ⟨U (Real.pi / 2), h.2.1, h.2.2.1, ?_, ?_, h.2.2.2.2.2⟩
    · simpa only [abs_of_nonneg ht] using h.2.2.2.1
    · simpa only [abs_of_nonneg ht] using h.2.2.2.2.1

end CStarAbsorption
