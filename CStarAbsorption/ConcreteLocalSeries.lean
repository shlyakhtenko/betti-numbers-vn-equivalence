import CStarAbsorption.AmbientDerivationSeries

/-! # The ambient series on the actual represented core -/
namespace CStarAbsorption
open Complementation

noncomputable def concreteCoreIsometry (G : Type) [Group G]
    {A : Type} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) :
    ConcreteExtensionCore G ρ →ₗᵢ[ℂ] extensionAlgebra G where
  toLinearMap := (concreteExtensionEvaluation G ρ).range.subtype.toLinearMap
  norm_map' _ := rfl

theorem concreteCoreIsometry_star (G : Type) [Group G]
    {A : Type} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) (a : ConcreteExtensionCore G ρ) :
    concreteCoreIsometry G ρ (star a) = star (concreteCoreIsometry G ρ a) := rfl

theorem ambientDerivationSeries_exists_of_normSeries {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (D : E →ₗ[ℂ] E) (ι : E →ₗᵢ[ℂ] F)
    (h : ∃ r : ℝ, 0 < r ∧ ∀ a : E, ∀ z : ℂ, ‖z‖ < r →
      Summable (fun j => ‖(z ^ j / (j.factorial : ℂ)) • (D : E → E)^[j] a‖)) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : E, ∀ z : ℂ, ‖z‖ < r →
      HasSum (fun j : ℕ => (z ^ j / (j.factorial : ℂ)) • ι ((D ^ j) a))
        (ambientDerivationSeries D ι z a) := by
  obtain ⟨r, hr, hsum⟩ := h
  exact ⟨r, hr, fun a z hz => ambientDerivationSeries_hasSum D ι z a (hsum a z hz)⟩

theorem freeGroupCore_ambientSeries_exists (n : ℕ)
    (D : ConcreteExtensionCore (FreeGroup (Fin n)) (groupCoreInclusion (FreeGroup (Fin n))) →ₗ[ℂ]
      ConcreteExtensionCore (FreeGroup (Fin n)) (groupCoreInclusion (FreeGroup (Fin n))))
    (hD : ∀ a b, D (a * b) = a * D b + D a * b) :
    ∃ r : ℝ, 0 < r ∧ ∀ a, ∀ z : ℂ, ‖z‖ < r →
      HasSum (fun j : ℕ => (z ^ j / (j.factorial : ℂ)) •
        concreteCoreIsometry (FreeGroup (Fin n)) (groupCoreInclusion (FreeGroup (Fin n)))
          ((D ^ j) a))
        (ambientDerivationSeries D
          (concreteCoreIsometry (FreeGroup (Fin n)) (groupCoreInclusion (FreeGroup (Fin n)))) z a) :=
  ambientDerivationSeries_exists_of_normSeries D
    (concreteCoreIsometry (FreeGroup (Fin n)) (groupCoreInclusion (FreeGroup (Fin n))))
    (freeGroupCore_derivation_normSeries n D hD)

end CStarAbsorption
