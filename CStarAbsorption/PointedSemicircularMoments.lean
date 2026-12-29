import CStarAbsorption.SemicircularMoments
import CStarAbsorption.SemicircularComplexCalculus

/-! Standard semicircular moments for any pointed index space. -/
namespace CStarAbsorption
variable (I : Type*) [One I]

theorem pointed_semicircular_polynomial_expectation (p : Polynomial ℂ) :
    vacuumFunctional (Polynomial.aeval (semicircularOperator I) p) =
      vacuumFunctional (Polynomial.aeval (semicircularOperator PUnit.{1}) p) :=
  (polynomial_vacuum_expectation (G := I) p).trans
    (polynomial_vacuum_expectation (G := PUnit.{1}) p).symm

theorem pointed_semicircular_power_expectation (n : ℕ) :
    vacuumFunctional (semicircularOperator I ^ n) = semicircularMoment PUnit.{1} n := by
  simpa only [map_pow, Polynomial.aeval_X, semicircularMoment] using
    pointed_semicircular_polynomial_expectation I (Polynomial.X ^ n)

theorem pointed_semicircular_odd_moment (n : ℕ) (hn : n % 2 = 1) :
    vacuumFunctional (semicircularOperator I ^ n) = 0 :=
  (pointed_semicircular_power_expectation I n).trans (semicircularMoment_odd PUnit.{1} n hn)

theorem pointed_semicircular_even_moment (n : ℕ) :
    vacuumFunctional (semicircularOperator I ^ (2 * n)) = (catalan n : ℂ) :=
  (pointed_semicircular_power_expectation I (2 * n)).trans (semicircularMoment_even PUnit.{1} n)

theorem pointed_semicircular_continuous_expectation (f : C(SemicircleInterval, ℂ)) :
    vacuumFunctional (semicircularComplexCalculus I f) =
      vacuumFunctional (semicircularComplexCalculus PUnit.{1} f) := by
  refine (intervalComplexPolynomial_dense PUnit.{1}).induction_on f ?_ ?_
  · exact isClosed_eq ((vacuumFunctionalCLM I).continuous.comp
      (semicircularComplexCalculus_isometry I).continuous)
      ((vacuumFunctionalCLM PUnit.{1}).continuous.comp
        (semicircularComplexCalculus_isometry PUnit.{1}).continuous)
  · intro p
    simpa only [semicircularComplexCalculus_polynomial] using
      pointed_semicircular_polynomial_expectation I p

theorem pointed_semicircular_state (f : C(SemicircleInterval, ℂ)) :
    vacuumFunctional (semicircularComplexCalculus I f) = semicircleIntervalComplexIntegral f :=
  (pointed_semicircular_continuous_expectation I f).trans
    (semicircularComplexCalculus_vacuum PUnit.{1} f)

end CStarAbsorption
