import CStarAbsorption.ConcreteApproximationGeometry
import CStarAbsorption.NormCAAP

/-! # Norm-CAAP criteria with concrete generation hypotheses discharged -/
namespace CStarAbsorption
open Complementation Filter
open scoped Topology
variable (G : Type) [Group G]
variable {A : Type} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

theorem concreteNormCAAP_of_generator_limits {I : Type*}
    (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) (hρ : DenseRange ρ)
    (s : Set A) (hs : StarAlgebra.adjoin ℂ s = ⊤) (l : Filter I) [l.NeBot]
    (α : I → extensionAlgebra G ≃⋆ₐ[ℂ] extensionAlgebra G)
    (hα : ∀ i, Isometry (α i))
    (htrace : ∀ i b, extensionState G (α i b) = extensionState G b)
    (Q : StarSubalgebra ℂ (extensionAlgebra G)) (hfix : ∀ i, Set.EqOn (α i) id Q)
    (hconv : ∀ a ∈ s, Tendsto (fun i => α i (reducedInclusion G (ρ a))) l
      (𝓝 (reducedInclusion G (ρ a))))
    (ξ : I → A) (hξ : Tendsto (fun i => α i (reducedInclusion G (ρ (ξ i)))) l
      (𝓝 (concreteSemicircular G))) :
    RelativeNormCAAP (extensionState G) (concreteCoefficientAlgebra G) Q := by
  apply relativeNormCAAP_of_approximating_family (extensionState G)
    (concreteCoefficientAlgebra G) Q {concreteSemicircular G}
    (concreteCoefficient_semicircular_generates G) l α htrace hfix
    (concreteCoefficient_tendsto_of_generators G ρ hρ s hs
      (fun i => (α i : extensionAlgebra G →⋆ₐ[ℂ] extensionAlgebra G)) l hα hconv)
  intro a ha
  have he : a = concreteSemicircular G := Set.mem_singleton_iff.mp ha
  subst a
  exact ⟨fun i => reducedInclusion G (ρ (ξ i)), fun i => ⟨ρ (ξ i), rfl⟩, hξ⟩

theorem concreteNormCAAPWithImplementation_of_generator_limits {I : Type*}
    (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) (hρ : DenseRange ρ)
    (s : Set A) (hs : StarAlgebra.adjoin ℂ s = ⊤) (l : Filter I) [l.NeBot]
    (α : I → extensionAlgebra G ≃⋆ₐ[ℂ] extensionAlgebra G)
    (hα : ∀ i, Isometry (α i))
    (htrace : ∀ i b, extensionState G (α i b) = extensionState G b)
    (Q E : StarSubalgebra ℂ (extensionAlgebra G)) (hfix : ∀ i, Set.EqOn (α i) id Q)
    (hconv : ∀ a ∈ s, Tendsto (fun i => α i (reducedInclusion G (ρ a))) l
      (𝓝 (reducedInclusion G (ρ a))))
    (ξ : I → A) (hξ : Tendsto (fun i => α i (reducedInclusion G (ρ (ξ i)))) l
      (𝓝 (concreteSemicircular G)))
    (U : I → extensionAlgebra G)
    (hU : ∀ i, star (U i) * U i = 1 ∧ U i * star (U i) = 1)
    (hUlim : Tendsto U l (𝓝 1))
    (himpl : ∀ i, Set.EqOn (α i) (fun b => U i * b * star (U i)) E) :
    RelativeNormCAAPWithImplementation (extensionState G) (concreteCoefficientAlgebra G) Q E := by
  apply relativeNormCAAPWithImplementation_of_approximating_family (extensionState G)
    (concreteCoefficientAlgebra G) Q E {concreteSemicircular G}
    (concreteCoefficient_semicircular_generates G) l α htrace hfix
    (concreteCoefficient_tendsto_of_generators G ρ hρ s hs
      (fun i => (α i : extensionAlgebra G →⋆ₐ[ℂ] extensionAlgebra G)) l hα hconv)
    _ U hU hUlim himpl
  intro a ha
  have he : a = concreteSemicircular G := Set.mem_singleton_iff.mp ha
  subst a
  exact ⟨fun i => reducedInclusion G (ρ (ξ i)), fun i => ⟨ρ (ξ i), rfl⟩, hξ⟩

end CStarAbsorption
