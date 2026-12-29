import FreeComplements.Operator.ClosedCutoffComparison

/-! # F03: equality of polynomial traces of the two Gram operators -/

namespace FreeComplements

theorem cyclicFunctional_mul_pow {B : Type*} [Monoid B] (τ : B → ℂ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (a b : B) (n : ℕ) :
    τ ((a * b) ^ n) = τ ((b * a) ^ n) := by
  cases n with
  | zero => simp only [pow_zero]
  | succ n =>
    calc
      τ ((a * b) ^ (n + 1)) = τ (a * ((b * a) ^ n * b)) := by
        congr 1
        rw [pow_succ, ← mul_assoc, mul_pow_mul, mul_assoc]
      _ = τ (((b * a) ^ n * b) * a) := hτ _ _
      _ = τ ((b * a) ^ (n + 1)) := by rw [mul_assoc, ← pow_succ]

theorem cyclicLinearFunctional_mul_polynomial {B : Type*} [Ring B] [Algebra ℝ B]
    (τ : B →ₗ[ℝ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (a b : B) (q : Polynomial ℝ) :
    τ (Polynomial.aeval (a * b) q) = τ (Polynomial.aeval (b * a) q) := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr => simp only [map_add, hq, hr]
  | monomial n r =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, map_smul, cyclicFunctional_mul_pow τ hτ a b n]

theorem tracialFunctional_gram_polynomial {B : Type*} [CStarAlgebra B]
    (τ : B →ₗ[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (Y : B) (q : Polynomial ℝ) :
    τ (Polynomial.aeval (Y * star Y) q) = τ (Polynomial.aeval (star Y * Y) q) :=
  cyclicLinearFunctional_mul_polynomial (τ.restrictScalars ℝ) hτ Y (star Y) q

theorem tracialFunctional_gram_cfc_polynomial {B : Type*} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B]
    (τ : B →ₗ[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (Y : B) (q : Polynomial ℝ) :
    τ (cfc q.eval (Y * star Y)) = τ (cfc q.eval (star Y * Y)) := by
  rw [cfc_polynomial q _ (IsSelfAdjoint.of_nonneg (mul_star_self_nonneg Y)),
    cfc_polynomial q _ (IsSelfAdjoint.of_nonneg (star_mul_self_nonneg Y))]
  exact tracialFunctional_gram_polynomial τ hτ Y q

end FreeComplements
