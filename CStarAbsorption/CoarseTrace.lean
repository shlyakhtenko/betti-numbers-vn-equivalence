import CStarAbsorption.CoarseDerivation
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-! # Tensor trace and partial traces on the algebraic coarse bimodule -/
namespace CStarAbsorption

open scoped TensorProduct
open MulOpposite

variable (A : Type*) [Ring A] [Algebra ℂ A]

/-- Contract the second tensor factor against the given functional. -/
noncomputable def coarsePartialRight (τ : A →ₗ[ℂ] ℂ) : CoarseTensor A →ₗ[ℂ] A :=
  (TensorProduct.rid ℂ A).toLinearMap.comp
    (TensorProduct.map LinearMap.id (τ.comp (opLinearEquiv ℂ).symm.toLinearMap))

/-- Contract the first factor and remove the opposite tag on the second. -/
noncomputable def coarsePartialLeft (τ : A →ₗ[ℂ] ℂ) : CoarseTensor A →ₗ[ℂ] A :=
  (TensorProduct.lid ℂ A).toLinearMap.comp
    (TensorProduct.map τ (opLinearEquiv ℂ).symm.toLinearMap)

noncomputable def coarseTrace (τ : A →ₗ[ℂ] ℂ) : CoarseTensor A →ₗ[ℂ] ℂ :=
  τ.comp (coarsePartialRight A τ)

theorem coarsePartialRight_tmul (τ : A →ₗ[ℂ] ℂ) (a b : A) :
    coarsePartialRight A τ (a ⊗ₜ[ℂ] op b) = τ b • a := by
  simp [coarsePartialRight]

theorem coarsePartialLeft_tmul (τ : A →ₗ[ℂ] ℂ) (a b : A) :
    coarsePartialLeft A τ (a ⊗ₜ[ℂ] op b) = τ a • b := by
  simp [coarsePartialLeft]

theorem coarseTrace_tmul (τ : A →ₗ[ℂ] ℂ) (a b : A) :
    coarseTrace A τ (a ⊗ₜ[ℂ] op b) = τ a * τ b := by
  simp [coarseTrace, coarsePartialRight_tmul, mul_comm]

theorem coarseTrace_partialLeft (τ : A →ₗ[ℂ] ℂ) (U : CoarseTensor A) :
    τ (coarsePartialLeft A τ U) = coarseTrace A τ U := by
  induction U using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [coarsePartialLeft, coarseTrace, coarsePartialRight, mul_comm]
  | add U V hU hV => simp [hU, hV]

theorem coarseTrace_mul_comm (τ : A →ₗ[ℂ] ℂ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (U V : CoarseTensor A) :
    coarseTrace A τ (U * V) = coarseTrace A τ (V * U) := by
  induction U using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction V using TensorProduct.induction_on with
    | zero => simp
    | tmul c d =>
      change coarseTrace A τ ((a ⊗ₜ[ℂ] op (unop b)) * (c ⊗ₜ[ℂ] op (unop d))) =
        coarseTrace A τ ((c ⊗ₜ[ℂ] op (unop d)) * (a ⊗ₜ[ℂ] op (unop b)))
      simp only [coarseTensor_mul, coarseTrace_tmul]
      exact congrArg₂ (· * ·) (hτ a c) (hτ (unop d) (unop b))
    | add V W hV hW => simp [mul_add, add_mul, hV, hW]
  | add U W hU hW => simp [mul_add, add_mul, hU, hW]

theorem coarseTrace_left (τ : A →ₗ[ℂ] ℂ) (a : A) (U : CoarseTensor A) :
    coarseTrace A τ (coarseLeft A a U) = τ (a * coarsePartialRight A τ U) := by
  induction U using TensorProduct.induction_on with
  | zero => simp [coarseLeft]
  | tmul b c =>
    simp [coarseLeft, coarseTrace, coarsePartialRight,
      Algebra.TensorProduct.tmul_mul_tmul, mul_comm]
  | add U V hU hV => simp [coarseLeft, mul_add] at hU hV ⊢; rw [hU, hV]

theorem coarseTrace_right (τ : A →ₗ[ℂ] ℂ) (b : A) (U : CoarseTensor A) :
    coarseTrace A τ (coarseRight A U b) = τ (coarsePartialLeft A τ U * b) := by
  induction U using TensorProduct.induction_on with
  | zero => simp [coarseRight]
  | tmul a c =>
    simp [coarseRight, coarseTrace, coarsePartialRight, coarsePartialLeft,
      Algebra.TensorProduct.tmul_mul_tmul, mul_comm]
  | add U V hU hV => simp [coarseRight, mul_add, add_mul] at hU hV ⊢; rw [hU, hV]

variable [StarRing A] [StarModule ℂ A]

theorem coarseTrace_dagger (τ : A →ₗ[ℂ] ℂ) (hτ : ∀ a, τ (star a) = star (τ a))
    (U : CoarseTensor A) : coarseTrace A τ (coarseDagger A U) = star (coarseTrace A τ U) := by
  induction U using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp [coarseDagger_tmul, coarseTrace, coarsePartialRight, hτ, star_mul]
  | add U V hU hV => simp [hU, hV]

/-- Algebraic conjugate variable; Hilbert-space adjoint domains are a separate obligation. -/
def IsCoarseConjugateVariable (τ : A →ₗ[ℂ] ℂ) (δ : CoarseDerivation A) (ξ : A) : Prop :=
  star ξ = ξ ∧ ∀ b, τ (ξ * b) = coarseTrace A τ (δ.toLinearMap b)

omit [StarModule ℂ A] in
theorem coarseConjugateVariable_mean_zero (τ : A →ₗ[ℂ] ℂ) (δ : CoarseDerivation A)
    (ξ : A) (hξ : IsCoarseConjugateVariable A τ δ ξ) : τ ξ = 0 := by
  simpa only [mul_one, coarseDerivation_one, map_zero] using hξ.2 1

omit [StarModule ℂ A] in
theorem coarseConjugateVariable_unique (τ : A →ₗ[ℂ] ℂ)
    (hfaithful : ∀ a, τ (star a * a) = 0 → a = 0) (δ : CoarseDerivation A)
    (ξ η : A) (hξ : IsCoarseConjugateVariable A τ δ ξ)
    (hη : IsCoarseConjugateVariable A τ δ η) : ξ = η := by
  apply sub_eq_zero.mp
  apply hfaithful
  simp only [star_sub, hξ.1, hη.1, sub_mul, map_sub, hξ.2, hη.2, sub_self]

omit [StarModule ℂ A] in
theorem coarseConjugateVariable_product (τ : A →ₗ[ℂ] ℂ) (δ : CoarseDerivation A)
    (ξ : A) (hξ : IsCoarseConjugateVariable A τ δ ξ) (a b : A) :
    τ (ξ * (a * b)) = τ (a * coarsePartialRight A τ (δ.toLinearMap b)) +
      τ (coarsePartialLeft A τ (δ.toLinearMap a) * b) := by
  rw [hξ.2, δ.leibniz', map_add, coarseTrace_left, coarseTrace_right]

end CStarAbsorption
