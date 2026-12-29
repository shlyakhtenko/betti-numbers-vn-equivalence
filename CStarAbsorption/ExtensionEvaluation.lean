import CStarAbsorption.AlgebraicExtension

/-! # Representing the algebraic extension and its divergence -/
namespace CStarAbsorption
open LinearAlgebra

variable {A O : Type} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  [Ring O] [Algebra ℂ O] [StarRing O] [StarModule ℂ O]

noncomputable def extensionEvaluationFactors (ρ : A →⋆ₐ[ℂ] O) (z : O) (hz : star z = z) :
    (i : Bool) → ExtensionFactor A i →⋆ₐ[ℂ] O
  | false => ρ
  | true => polynomialAevalStarHom z hz

noncomputable def extensionEvaluation (ρ : A →⋆ₐ[ℂ] O) (z : O) (hz : star z = z) :
    AlgebraicExtension A →⋆ₐ[ℂ] O :=
  freeProductLiftStarHom (ExtensionFactor A) (extensionEvaluationFactors ρ z hz)

theorem extensionEvaluation_coefficient (ρ : A →⋆ₐ[ℂ] O) (z : O) (hz : star z = z) (a : A) :
    extensionEvaluation ρ z hz (extensionCoefficient A a) = ρ a :=
  freeProductLift_factor (ExtensionFactor A) (extensionEvaluationFactors ρ z hz) false a

theorem extensionEvaluation_polynomial (ρ : A →⋆ₐ[ℂ] O) (z : O) (hz : star z = z)
    (p : Polynomial ℂ) :
    extensionEvaluation ρ z hz (extensionPolynomial A p) = Polynomial.aeval z p :=
  freeProductLift_factor (ExtensionFactor A) (extensionEvaluationFactors ρ z hz) true p

theorem extensionEvaluation_variable (ρ : A →⋆ₐ[ℂ] O) (z : O) (hz : star z = z) :
    extensionEvaluation ρ z hz (extensionVariable A) = z := by
  rw [extensionVariable, extensionEvaluation_polynomial, Polynomial.aeval_X]

theorem extensionEvaluation_sandwich (ρ : A →⋆ₐ[ℂ] O) (z : O) (hz : star z = z)
    (U : CoarseTensor A) :
    extensionEvaluation ρ z hz (coarseSandwich (extensionCoefficient A) (extensionVariable A) U) =
      coarseSandwich ρ z U := by
  induction U using TensorProduct.induction_on with
  | zero => rw [(coarseSandwich _ _).map_zero, map_zero, (coarseSandwich _ _).map_zero]
  | tmul a b =>
    change extensionEvaluation ρ z hz (coarseSandwich (extensionCoefficient A)
      (extensionVariable A) (a ⊗ₜ[ℂ] MulOpposite.op (MulOpposite.unop b))) = _
    rw [coarseSandwich_tmul, map_mul, map_mul, extensionEvaluation_coefficient,
      extensionEvaluation_coefficient, extensionEvaluation_variable]
    exact (coarseSandwich_tmul ρ z a (MulOpposite.unop b)).symm
  | add U V hU hV => rw [map_add, map_add, map_add, hU, hV]

theorem extensionEvaluation_derivation_coefficient (ρ : A →⋆ₐ[ℂ] O) (z : O)
    (hz : star z = z) (δ : CoarseDerivation A) (ξ a : A) :
    extensionEvaluation ρ z hz (extensionDerivation A δ ξ (extensionCoefficient A a)) =
      coarseSandwich ρ z (δ.toLinearMap a) := by
  rw [extensionDerivation_coefficient, extensionEvaluation_sandwich]

theorem extensionEvaluation_derivation_variable (ρ : A →⋆ₐ[ℂ] O) (z : O)
    (hz : star z = z) (δ : CoarseDerivation A) (ξ : A) :
    extensionEvaluation ρ z hz (extensionDerivation A δ ξ (extensionVariable A)) = -ρ ξ := by
  rw [extensionDerivation_variable, map_neg, extensionEvaluation_coefficient]

noncomputable def extensionPullback (ρ : A →⋆ₐ[ℂ] O) (z : O) (hz : star z = z)
    (τ : O →ₗ[ℂ] ℂ) : AlgebraicExtension A →ₗ[ℂ] ℂ :=
  τ.comp (extensionEvaluation ρ z hz).toLinearMap

theorem extensionPullback_tracial (ρ : A →⋆ₐ[ℂ] O) (z : O) (hz : star z = z)
    (τ : O →ₗ[ℂ] ℂ) (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (a b : AlgebraicExtension A) :
    extensionPullback ρ z hz τ (a * b) = extensionPullback ρ z hz τ (b * a) := by
  change τ (extensionEvaluation ρ z hz (a * b)) = τ (extensionEvaluation ρ z hz (b * a))
  rw [map_mul (extensionEvaluation ρ z hz) a b, map_mul (extensionEvaluation ρ z hz) b a]
  exact hτ _ _

theorem extensionDivergence_cyclic (φ : AlgebraicExtension A →ₗ[ℂ] ℂ)
    (hφ : ∀ a b, φ (a * b) = φ (b * a)) (δ : CoarseDerivation A) (ξ : A)
    (a b : AlgebraicExtension A) :
    φ (extensionDerivation A δ ξ (a * b)) = φ (extensionDerivation A δ ξ (b * a)) := by
  rw [extensionDerivation_leibniz, extensionDerivation_leibniz, map_add, map_add,
    hφ a (extensionDerivation A δ ξ b), hφ (extensionDerivation A δ ξ a) b, add_comm]

end CStarAbsorption
