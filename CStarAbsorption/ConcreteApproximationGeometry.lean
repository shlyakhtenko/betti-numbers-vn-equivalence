import CStarAbsorption.CoreFiniteGeneration
import CStarAbsorption.AsymptoticFixedAlgebra

/-! # Generation and convergence for the concrete coefficient inclusion -/
namespace CStarAbsorption
open Complementation Filter
open scoped Topology
variable (G : Type) [Group G]
variable {A : Type} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

noncomputable def concreteCoefficientAlgebra : StarSubalgebra ℂ (extensionAlgebra G) :=
  (reducedInclusion G).range

theorem concreteExtension_closed_generators (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G)
    (hρ : DenseRange ρ) (s : Set A) (hs : StarAlgebra.adjoin ℂ s = ⊤) :
    (StarAlgebra.adjoin ℂ ((fun a : A => reducedInclusion G (ρ a)) '' s ∪
      {concreteSemicircular G})).topologicalClosure = ⊤ := by
  let T := (StarAlgebra.adjoin ℂ ((fun a : A => reducedInclusion G (ρ a)) '' s ∪
    {concreteSemicircular G})).topologicalClosure
  have hle : StarAlgebra.adjoin ℂ
      ((fun a => concreteCoreEvaluation G ρ (extensionCoefficient A a)) '' s ∪
        {concreteCoreEvaluation G ρ (extensionVariable A)}) ≤
      StarSubalgebra.comap (concreteExtensionEvaluation G ρ).range.subtype T := by
    apply StarAlgebra.adjoin_le
    rintro b (⟨a, ha, rfl⟩ | rfl)
    · change concreteExtensionEvaluation G ρ (extensionCoefficient A a) ∈ T
      rw [concreteExtensionEvaluation_coefficient]
      exact (StarAlgebra.adjoin ℂ _).le_topologicalClosure
        (StarAlgebra.subset_adjoin ℂ _ (Or.inl ⟨a, ha, rfl⟩))
    · change concreteExtensionEvaluation G ρ (extensionVariable A) ∈ T
      rw [concreteExtensionEvaluation_variable]
      exact (StarAlgebra.adjoin ℂ _).le_topologicalClosure
        (StarAlgebra.subset_adjoin ℂ _ (Or.inr rfl))
  rw [concreteCore_star_generators G ρ s hs] at hle
  apply top_unique
  intro b _
  exact (concreteCore_inclusion_dense G ρ hρ).induction_on b
    (StarAlgebra.adjoin ℂ _).isClosed_topologicalClosure (fun a => hle (show a ∈ (⊤ : StarSubalgebra ℂ _) from trivial))

theorem concreteCoefficient_tendsto_of_generators {I : Type*}
    (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) (hρ : DenseRange ρ)
    (s : Set A) (hs : StarAlgebra.adjoin ℂ s = ⊤)
    (α : I → extensionAlgebra G →⋆ₐ[ℂ] extensionAlgebra G) (l : Filter I)
    (hα : ∀ i, Isometry (α i))
    (hconv : ∀ a ∈ s, Tendsto (fun i => α i (reducedInclusion G (ρ a))) l
      (𝓝 (reducedInclusion G (ρ a)))) :
    ∀ b ∈ concreteCoefficientAlgebra G, Tendsto (fun i => α i b) l (𝓝 b) := by
  let T := asymptoticFixedSubalgebra α l
  have hle : StarAlgebra.adjoin ℂ s ≤ T.comap ((reducedInclusion G).comp ρ) :=
    StarAlgebra.adjoin_le hconv
  rw [hs] at hle
  have hc (b : reducedGroupAlgebra G) : reducedInclusion G b ∈ T := by
    refine hρ.induction_on b ?_ ?_
    · exact (asymptoticFixedSubalgebra_isClosed α l hα).preimage
        (reducedInclusion_isometry G).continuous
    · intro a
      exact hle (show a ∈ (⊤ : StarSubalgebra ℂ A) from trivial)
  rintro b ⟨a, rfl⟩
  exact hc a

theorem concreteCoefficientAlgebra_isClosed :
    IsClosed (concreteCoefficientAlgebra G : Set (extensionAlgebra G)) :=
  (reducedInclusion_isometry G).isClosedEmbedding.isClosed_range

theorem concreteCoefficient_semicircular_generates :
    (StarAlgebra.adjoin ℂ ((concreteCoefficientAlgebra G : Set (extensionAlgebra G)) ∪
      {concreteSemicircular G})).topologicalClosure = ⊤ := by
  have h := concreteExtension_closed_generators G
    (StarAlgHom.id ℂ (reducedGroupAlgebra G)) denseRange_id Set.univ (by
      apply top_unique
      intro a _
      exact StarAlgebra.subset_adjoin ℂ _ (Set.mem_univ a))
  change (StarAlgebra.adjoin ℂ
    ((fun a : reducedGroupAlgebra G => reducedInclusion G a) '' Set.univ ∪
      {concreteSemicircular G})).topologicalClosure = ⊤ at h
  rw [Set.image_univ] at h
  exact h

end CStarAbsorption
