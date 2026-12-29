import CStarAbsorption.ConcreteDescent

/-! # Density of the represented algebraic core -/
namespace CStarAbsorption
open Complementation

variable (G : Type) [Group G]
variable {A : Type} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

noncomputable def concreteAmbientEvaluation (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) :
    AlgebraicExtension A →⋆ₐ[ℂ] (ListHilbert G →L[ℂ] ListHilbert G) :=
  (extensionAlgebra G).subtype.comp (concreteExtensionEvaluation G ρ)

theorem concreteAmbientEvaluation_coefficient (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) (a : A) :
    concreteAmbientEvaluation G ρ (extensionCoefficient A a) = reducedInclusionCLM G (ρ a) := by
  change (concreteExtensionEvaluation G ρ (extensionCoefficient A a) :
    ListHilbert G →L[ℂ] ListHilbert G) = _
  rw [concreteExtensionEvaluation_coefficient]
  rfl

theorem concreteAmbientEvaluation_variable (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) :
    concreteAmbientEvaluation G ρ (extensionVariable A) = semicircularOperator G := by
  change (concreteExtensionEvaluation G ρ (extensionVariable A) :
    ListHilbert G →L[ℂ] ListHilbert G) = _
  rw [concreteExtensionEvaluation_variable]
  rfl

theorem reducedInclusion_mem_coreClosure (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G)
    (hρ : DenseRange ρ) (x : reducedGroupAlgebra G) :
    reducedInclusionCLM G x ∈ (concreteAmbientEvaluation G ρ).range.topologicalClosure := by
  refine hρ.induction_on x ?_ ?_
  · exact (concreteAmbientEvaluation G ρ).range.isClosed_topologicalClosure.preimage
      (reducedInclusionCLM G).continuous
  · intro a
    apply (concreteAmbientEvaluation G ρ).range.le_topologicalClosure
    exact ⟨extensionCoefficient A a, concreteAmbientEvaluation_coefficient G ρ a⟩

theorem concreteAmbientEvaluation_closure (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G)
    (hρ : DenseRange ρ) :
    (concreteAmbientEvaluation G ρ).range.topologicalClosure = extensionAlgebra G := by
  apply le_antisymm
  · apply StarSubalgebra.topologicalClosure_minimal
    · rintro x ⟨a, rfl⟩
      exact (concreteExtensionEvaluation G ρ a).property
    · exact StarSubalgebra.isClosed_topologicalClosure _
  · have hp : modelPolynomialAlgebra G ≤
        (concreteAmbientEvaluation G ρ).range.topologicalClosure := by
      apply StarAlgebra.adjoin_le
      rintro x (⟨g, rfl⟩ | rfl)
      · have h := reducedInclusion_mem_coreClosure G ρ hρ (regularElement g)
        rwa [reducedInclusionCLM_regular] at h
      · apply (concreteAmbientEvaluation G ρ).range.le_topologicalClosure
        exact ⟨extensionVariable A, concreteAmbientEvaluation_variable G ρ⟩
    exact StarSubalgebra.topologicalClosure_minimal hp
      (concreteAmbientEvaluation G ρ).range.isClosed_topologicalClosure

theorem concreteExtensionEvaluation_dense (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G)
    (hρ : DenseRange ρ) : DenseRange (concreteExtensionEvaluation G ρ) := by
  rw [DenseRange, Subtype.dense_iff, ← Set.range_comp]
  change (extensionAlgebra G : Set (ListHilbert G →L[ℂ] ListHilbert G)) ⊆
    closure (Set.range (concreteAmbientEvaluation G ρ))
  have h := congrArg (fun s : StarSubalgebra ℂ (ListHilbert G →L[ℂ] ListHilbert G) =>
    (s : Set (ListHilbert G →L[ℂ] ListHilbert G))) (concreteAmbientEvaluation_closure G ρ hρ)
  change closure (Set.range (concreteAmbientEvaluation G ρ)) = _ at h
  rw [h]

theorem concreteCore_inclusion_dense (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G)
    (hρ : DenseRange ρ) : DenseRange (concreteExtensionEvaluation G ρ).range.subtype := by
  apply (concreteExtensionEvaluation_dense G ρ hρ).mono
  rintro x ⟨a, rfl⟩
  exact ⟨concreteCoreEvaluation G ρ a, rfl⟩

noncomputable def groupCoreInclusion : groupStarAlgebra G →⋆ₐ[ℂ] reducedGroupAlgebra G :=
  StarSubalgebra.inclusion (groupStarAlgebra G).le_topologicalClosure

theorem groupCoreInclusion_dense : DenseRange (groupCoreInclusion G) := by
  change DenseRange (Set.inclusion (groupStarAlgebra G).le_topologicalClosure)
  exact (denseRange_inclusion_iff _).mpr Set.Subset.rfl

theorem groupPolynomialCore_dense :
    DenseRange (concreteExtensionEvaluation G (groupCoreInclusion G)).range.subtype :=
  concreteCore_inclusion_dense G (groupCoreInclusion G) (groupCoreInclusion_dense G)

end CStarAbsorption
