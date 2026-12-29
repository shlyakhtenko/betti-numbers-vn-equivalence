import CStarAbsorption.AbstractDivergence
import CStarAbsorption.ConcreteFactors

/-! # Concrete free-state specialization of zero divergence -/
namespace CStarAbsorption

variable {I J O : Type*} [Ring O] [Algebra ℂ O]

theorem centeredReducedWord_reindex (f : I → J) (hf : Function.Injective f)
    (S : J → Subalgebra ℂ O) (φ : O →ₗ[ℂ] ℂ) {j : Option I} {x : O}
    (hx : CenteredReducedWord (fun i => S (f i)) φ j x) :
    CenteredReducedWord S φ (j.map f) x := by
  induction hx with
  | nil => exact .nil
  | @cons i a ha hc j x hx hj ih =>
    apply CenteredReducedWord.cons (f i) a ha hc ih
    intro he
    apply hj
    cases j with
    | none => simp at he
    | some k => exact congrArg some (hf (Option.some.inj he))

theorem freeFactorFamily_reindex (f : I → J) (hf : Function.Injective f)
    (S : J → Subalgebra ℂ O) (φ : O →ₗ[ℂ] ℂ) (hS : FreeFactorFamily S φ) :
    FreeFactorFamily (fun i => S (f i)) φ := by
  intro i x hx
  exact hS (f i) x (centeredReducedWord_reindex f hf S φ hx)

variable (G : Type) [Group G]

theorem concreteSemicircular_mem_modelFactor :
    concreteSemicircular G ∈ (modelFactorInclusion G false).range.toSubalgebra := by
  change concreteSemicircular G ∈ (semicircularInclusion G).range
  refine ⟨intervalComplexPolynomial Polynomial.X, ?_⟩
  apply Subtype.ext
  change semicircularComplexCalculus G (intervalComplexPolynomial Polynomial.X) =
    semicircularOperator G
  rw [semicircularComplexCalculus_polynomial, Polynomial.aeval_X]

variable {A : Type} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

theorem concreteExtensionEvaluation_mem_factor (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G)
    (i : Bool) (a : AlgebraicExtension A) (ha : a ∈ extensionFactorRange A i) :
    concreteExtensionEvaluation G ρ a ∈ (modelFactorInclusion G (!i)).range.toSubalgebra := by
  cases i with
  | false =>
    change ∃ b : A, extensionCoefficient A b = a at ha
    obtain ⟨b, rfl⟩ := ha
    rw [concreteExtensionEvaluation_coefficient]
    exact ⟨ρ b, rfl⟩
  | true =>
    change ∃ p : Polynomial ℂ, extensionPolynomial A p = a at ha
    obtain ⟨p, rfl⟩ := ha
    change extensionEvaluation _ _ _ (extensionPolynomial A p) ∈ _
    rw [extensionEvaluation_polynomial]
    exact polynomial_aeval_mem_factor (fun i => (modelFactorInclusion G i).range.toSubalgebra)
      (concreteSemicircular G) (concreteSemicircular_mem_modelFactor G) p

theorem concreteExtensionFunctional_free (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) :
    FreeFactorFamily (extensionFactorRange A) (concreteExtensionFunctional G ρ) := by
  apply freeFactorFamily_pullback (concreteExtensionEvaluation G ρ).toAlgHom
    (extensionFactorRange A) (fun i => (modelFactorInclusion G (!i)).range.toSubalgebra)
    (extensionState G).toLinearMap (concreteExtensionEvaluation_mem_factor G ρ)
  exact freeFactorFamily_reindex Bool.not (by intro a b h; cases a <;> cases b <;> simp_all)
    (fun i => (modelFactorInclusion G i).range.toSubalgebra)
    (extensionState G).toLinearMap (modelFactorInclusion_free G)

theorem concreteExtensionFunctional_variable_pow
    (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) (n : ℕ) :
    concreteExtensionFunctional G ρ (extensionVariable A ^ n) =
      extensionState G (concreteSemicircular G ^ n) := by
  change extensionState G (concreteExtensionEvaluation G ρ (extensionVariable A ^ n)) = _
  rw [map_pow (concreteExtensionEvaluation G ρ), concreteExtensionEvaluation_variable]

theorem concreteExtensionFunctional_variable_zero (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) :
    concreteExtensionFunctional G ρ (extensionVariable A) = 0 := by
  have h := concreteExtensionFunctional_variable_pow G ρ 1
  rw [concreteSemicircular_moment, semicircularMoment_one, pow_one] at h
  exact h

theorem concreteExtensionFunctional_variable_recurrence
    (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) (n : ℕ) :
    concreteExtensionFunctional G ρ (extensionVariable A ^ (n + 1)) =
      ∑ r ∈ Finset.range n, concreteExtensionFunctional G ρ (extensionVariable A ^ r) *
        concreteExtensionFunctional G ρ (extensionVariable A ^ (n - 1 - r)) := by
  simpa only [concreteExtensionFunctional_variable_pow] using
    concreteSemicircular_moment_recurrence G n

theorem concreteExtensionFunctional_coefficient_map (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) :
    (concreteExtensionFunctional G ρ).comp (extensionCoefficient A).toLinearMap =
      (canonicalTrace G).toLinearMap.comp ρ.toLinearMap := by
  ext a
  exact concreteExtensionFunctional_coefficient G ρ a

/-- All free-state and semicircle hypotheses are discharged for the concrete model. -/
theorem concreteExtension_zero_divergence (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G)
    (δ : CoarseDerivation A) (ξ : A)
    (hξ : IsCoarseConjugateVariable A ((canonicalTrace G).toLinearMap.comp ρ.toLinearMap) δ ξ)
    (x : AlgebraicExtension A) :
    concreteExtensionFunctional G ρ (extensionDerivation A δ ξ x) = 0 := by
  apply abstractExtension_zero_divergence A (concreteExtensionFunctional G ρ)
    (concreteExtensionFunctional_free G ρ) (concreteExtensionFunctional_one G ρ)
    (concreteExtensionFunctional_tracial G ρ) δ ξ
    (concreteExtensionFunctional_variable_zero G ρ)
    (concreteExtensionFunctional_variable_recurrence G ρ) ?_ x
  rw [concreteExtensionFunctional_coefficient_map]
  exact hξ

end CStarAbsorption
