import CStarAbsorption.CoarseTrace
import Mathlib.Tactic.LinearCombination

/-! # Algebraic integration by parts for a real coarse derivation -/
namespace CStarAbsorption

open scoped TensorProduct
open MulOpposite

variable (A : Type*) [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

theorem coarsePartialLeft_dagger (τ : A →ₗ[ℂ] ℂ)
    (hτ : ∀ a, τ (star a) = star (τ a)) (U : CoarseTensor A) :
    coarsePartialLeft A τ (coarseDagger A U) = star (coarsePartialRight A τ U) := by
  induction U using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [coarseDagger_tmul, coarsePartialLeft, coarsePartialRight, hτ]
  | add U V hU hV => simp [hU, hV]

theorem coarsePartialRight_dagger (τ : A →ₗ[ℂ] ℂ)
    (hτ : ∀ a, τ (star a) = star (τ a)) (U : CoarseTensor A) :
    coarsePartialRight A τ (coarseDagger A U) = star (coarsePartialLeft A τ U) := by
  induction U using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [coarseDagger_tmul, coarsePartialLeft, coarsePartialRight, hτ]
  | add U V hU hV => simp [hU, hV]

/-- The algebraic trace pairing, before passage to a Hilbert-space completion. -/
noncomputable def coarsePair (τ : A →ₗ[ℂ] ℂ) (U V : CoarseTensor A) : ℂ :=
  coarseTrace A τ (star U * V)

theorem coarsePair_tmul (τ : A →ₗ[ℂ] ℂ) (a b : A) (U : CoarseTensor A) :
    coarsePair A τ (a ⊗ₜ[ℂ] op b) U =
      coarseTrace A τ (coarseLeft A (star a) (coarseRight A U (star b))) := by
  simp [coarsePair, coarseLeft, coarseRight, ← mul_assoc,
    Algebra.TensorProduct.tmul_mul_tmul]

omit [StarRing A] [StarModule ℂ A] in
theorem coarseLeft_add (a : A) (U V : CoarseTensor A) :
    coarseLeft A a (U + V) = coarseLeft A a U + coarseLeft A a V := mul_add _ _ _

omit [StarRing A] [StarModule ℂ A] in
theorem coarseLeft_mul (a b : A) (U : CoarseTensor A) :
    coarseLeft A a (coarseLeft A b U) = coarseLeft A (a * b) U := by
  simp [coarseLeft, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul]

omit [StarModule ℂ A] in
theorem coarseConjugateVariable_triple (τ : A →ₗ[ℂ] ℂ) (δ : CoarseDerivation A)
    (ξ : A) (hξ : IsCoarseConjugateVariable A τ δ ξ) (a z b : A) :
    τ (ξ * (a * (z * b))) =
      τ ((a * z) * coarsePartialRight A τ (δ.toLinearMap b)) +
      coarseTrace A τ (coarseLeft A a (coarseRight A (δ.toLinearMap z) b)) +
      τ (coarsePartialLeft A τ (δ.toLinearMap a) * (z * b)) := by
  rw [hξ.2, δ.leibniz' a (z * b), δ.leibniz' z b, coarseLeft_add,
    coarseLeft_mul, map_add, map_add, coarseTrace_left, coarseTrace_right]

theorem coarseAdjoint_tmul_identity (τ : A →ₗ[ℂ] ℂ)
    (htr : ∀ a b, τ (a * b) = τ (b * a))
    (hstar : ∀ a, τ (star a) = star (τ a))
    (δ : CoarseDerivation A) (hδ : coarseDerivationIsReal A δ)
    (ξ : A) (hξ : IsCoarseConjugateVariable A τ δ ξ) (a b z : A) :
    coarsePair A τ (a ⊗ₜ[ℂ] op b) (δ.toLinearMap z) =
      τ (star (a * ξ * b - coarsePartialRight A τ (δ.toLinearMap a) * b -
        a * coarsePartialLeft A τ (δ.toLinearMap b)) * z) := by
  have h := coarseConjugateVariable_triple A τ δ ξ hξ (star a) z (star b)
  rw [hδ a, hδ b, coarsePartialRight_dagger A τ hstar,
    coarsePartialLeft_dagger A τ hstar, ← coarsePair_tmul] at h
  have hmain : τ (ξ * (star a * (z * star b))) = τ ((star b * ξ * star a) * z) := by
    simpa only [mul_assoc] using htr (ξ * (star a * z)) (star b)
  have hfirst : τ ((star a * z) * star (coarsePartialLeft A τ (δ.toLinearMap b))) =
      τ ((star (coarsePartialLeft A τ (δ.toLinearMap b)) * star a) * z) := by
    simpa only [mul_assoc] using
      htr (star a * z) (star (coarsePartialLeft A τ (δ.toLinearMap b)))
  have hlast : τ (star (coarsePartialRight A τ (δ.toLinearMap a)) * (z * star b)) =
      τ ((star b * star (coarsePartialRight A τ (δ.toLinearMap a))) * z) := by
    simpa only [mul_assoc] using
      htr (star (coarsePartialRight A τ (δ.toLinearMap a)) * z) (star b)
  rw [hmain, hfirst, hlast] at h
  simp only [star_sub, star_mul, hξ.1, sub_mul, map_sub, ← mul_assoc]
  linear_combination -h

/-- Algebraic adjoint candidate; the trace identity below verifies its meaning. -/
noncomputable def coarseAdjointMap (τ : A →ₗ[ℂ] ℂ) (δ : CoarseDerivation A) (ξ : A) :
    CoarseTensor A →ₗ[ℂ] A :=
  (LinearMap.mul' ℂ A).comp
      (TensorProduct.map (LinearMap.mulRight ℂ ξ) (opLinearEquiv ℂ).symm.toLinearMap) -
    (LinearMap.mul' ℂ A).comp
      (TensorProduct.map ((coarsePartialRight A τ).comp δ.toLinearMap)
        (opLinearEquiv ℂ).symm.toLinearMap) -
    (LinearMap.mul' ℂ A).comp
      (TensorProduct.map LinearMap.id
        (((coarsePartialLeft A τ).comp δ.toLinearMap).comp
          (opLinearEquiv ℂ).symm.toLinearMap))

omit [StarRing A] [StarModule ℂ A] in
theorem coarseAdjointMap_tmul (τ : A →ₗ[ℂ] ℂ) (δ : CoarseDerivation A) (ξ a b : A) :
    coarseAdjointMap A τ δ ξ (a ⊗ₜ[ℂ] op b) =
      a * ξ * b - coarsePartialRight A τ (δ.toLinearMap a) * b -
        a * coarsePartialLeft A τ (δ.toLinearMap b) := by
  simp [coarseAdjointMap]

theorem coarseAdjoint_identity (τ : A →ₗ[ℂ] ℂ)
    (htr : ∀ a b, τ (a * b) = τ (b * a))
    (hstar : ∀ a, τ (star a) = star (τ a))
    (δ : CoarseDerivation A) (hδ : coarseDerivationIsReal A δ)
    (ξ : A) (hξ : IsCoarseConjugateVariable A τ δ ξ)
    (U : CoarseTensor A) (z : A) :
    coarsePair A τ U (δ.toLinearMap z) = τ (star (coarseAdjointMap A τ δ ξ U) * z) := by
  induction U using TensorProduct.induction_on with
  | zero => simp [coarsePair]
  | tmul a b =>
    change coarsePair A τ (a ⊗ₜ[ℂ] op (unop b)) (δ.toLinearMap z) = _
    rw [coarseAdjoint_tmul_identity A τ htr hstar δ hδ ξ hξ]
    simp [coarseAdjointMap]
  | add U V hU hV =>
    simp only [coarsePair, star_add, add_mul, map_add] at hU hV ⊢
    rw [hU, hV]

end CStarAbsorption
