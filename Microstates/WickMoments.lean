import Microstates.AbelianWick
import CStarAbsorption.SemicircularIntegral

/-! Identify the Section 4 Wick convention with the concrete Fock-space model. -/
namespace Microstates.WickMoments
open CStarAbsorption WickChain
noncomputable section
variable {A : Type} [CStarAlgebra A] {x : A} {τ : A →ₗ[ℂ] ℂ}

theorem eval (x : A) (n : ℕ) :
    Polynomial.aeval x (semicircularPolynomial n) = wick x n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [semicircularPolynomial, wick]
  | one => simp [semicircularPolynomial, wick]
  | more n a b => rw [semicircularPolynomial, map_sub, map_mul, Polynomial.aeval_X, a, b, wick]

theorem coord (u : τ 1 = 1) (h : Standard τ x) :
    τ.comp (Polynomial.aeval x).toLinearMap = semicircularPolynomialBasis.coord 0 := by
  apply semicircularPolynomialBasis.ext
  intro n
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  rw [semicircularPolynomialBasis_apply, eval]
  cases n with
  | zero => simp [wick, u]
  | succ n => simp [h n]

theorem polynomial (u : τ 1 = 1) (h : Standard τ x) (p : Polynomial ℂ) :
    τ (Polynomial.aeval x p) =
      vacuumFunctional (Polynomial.aeval (semicircularOperator PUnit.{1}) p) :=
  (DFunLike.congr_fun (coord u h) p).trans (polynomial_vacuum_expectation p).symm

theorem iff_polynomial :
    (τ 1 = 1 ∧ Standard τ x) ↔ ∀ p : Polynomial ℂ,
      τ (Polynomial.aeval x p) =
        vacuumFunctional (Polynomial.aeval (semicircularOperator PUnit.{1}) p) := by
  refine ⟨fun h => polynomial h.1 h.2, fun h => ⟨?_, ?_⟩⟩
  · simpa [vacuumFunctional_one] using h 1
  · intro k
    rw [← eval, h]
    exact wickOperator_centered PUnit.{1} k

theorem power (u : τ 1 = 1) (h : Standard τ x) (n : ℕ) :
    τ (x^n) = semicircularMoment PUnit.{1} n := by
  simpa [semicircularMoment] using polynomial u h (Polynomial.X ^ n)

theorem integral (u : τ 1 = 1) (h : Standard τ x) (p : Polynomial ℂ) :
    τ (Polynomial.aeval x p) = ∫ t : ℝ, p.eval (t : ℂ) ∂semicircleMeasure :=
  (polynomial u h p).trans (polynomial_vacuum_semicircleMeasure p)

end
end Microstates.WickMoments
