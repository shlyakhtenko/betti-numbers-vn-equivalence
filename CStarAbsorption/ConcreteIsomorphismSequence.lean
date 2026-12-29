import CStarAbsorption.CAAPSequence
import CStarAbsorption.ConcreteAbsorptionCriterion
import CStarAbsorption.ModelSeparability

/-! # Approximating isomorphisms on the concrete reduced group algebra -/
namespace CStarAbsorption
open Filter
open scoped Topology
variable (G : Type) [Group G]

noncomputable def concreteCoefficientEquiv :
    reducedGroupAlgebra G ≃⋆ₐ[ℂ] concreteCoefficientAlgebra G :=
  StarAlgEquiv.ofInjective (reducedInclusion G) (reducedInclusion_isometry G).injective

/-- All topological and representation hypotheses are discharged in the concrete model. -/
theorem concrete_isomorphism_sequence [Countable G]
    (Q E : StarSubalgebra ℂ (extensionAlgebra G))
    (h : RelativeNormCAAPWithImplementation (extensionState G)
      (concreteCoefficientAlgebra G) Q E) :
    ∃ Φ : ℕ → reducedGroupAlgebra G ≃⋆ₐ[ℂ] extensionAlgebra G,
    ∃ U : ℕ → extensionAlgebra G,
      (∀ n b, extensionState G (Φ n b) = canonicalTrace G b) ∧
      (∀ n b, reducedInclusion G b ∈ Q → Φ n b = reducedInclusion G b) ∧
      (∀ b, Tendsto (fun n => Φ n b) atTop (𝓝 (reducedInclusion G b))) ∧
      (∀ n, star (U n) * U n = 1 ∧ U n * star (U n) = 1) ∧
      Tendsto U atTop (𝓝 1) ∧
      (∀ n b, reducedInclusion G b ∈ E →
        Φ n b = U n * reducedInclusion G b * star (U n)) := by
  letI : IsClosed (concreteCoefficientAlgebra G : Set (extensionAlgebra G)) :=
    concreteCoefficientAlgebra_isClosed G
  obtain ⟨Ψ, U, ht, hf, hc, hu, hU, hi⟩ :=
    relativeNormCAAPWithImplementation_isomorphism_sequence (extensionState G)
      (extensionState G).continuous (concreteCoefficientAlgebra G) Q E h
  refine ⟨fun n => (concreteCoefficientEquiv G).trans (Ψ n), U, ?_, ?_, ?_, hu, hU, ?_⟩
  · intro n b
    exact (ht n (concreteCoefficientEquiv G b)).trans (extensionState_inclusion b)
  · intro n b hb
    exact hf n (concreteCoefficientEquiv G b) hb
  · intro b
    exact hc (concreteCoefficientEquiv G b)
  · intro n b hb
    exact hi n (concreteCoefficientEquiv G b) hb

end CStarAbsorption
