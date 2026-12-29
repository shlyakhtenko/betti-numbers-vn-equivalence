import CStarAbsorption.TracialFreeProductComparison
import CStarAbsorption.PolynomialDivergence

/-! Semicircular moments in the given faithfully tracial source algebra. -/
namespace CStarAbsorption
open scoped ComplexOrder
variable {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

theorem semicircleComplexCoordinate_star : star semicircleComplexCoordinate = semicircleComplexCoordinate := by
  ext x
  simp [semicircleComplexCoordinate]

theorem tracialSourceSemicircular_star (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) :
    star (j semicircleComplexCoordinate) = j semicircleComplexCoordinate := by
  rw [← map_star, semicircleComplexCoordinate_star]

theorem tracialSourceSemicircular_moment (τ : FaithfulTracialState C)
    (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C)
    (hj : ∀ a, τ.positiveMap (j a) = semicircleIntervalComplexIntegral a) (n : ℕ) :
    τ.positiveMap ((j semicircleComplexCoordinate) ^ n) = semicircularMoment PUnit.{1} n := by
  rw [← map_pow, hj]
  rw [← pointed_semicircular_state PUnit.{1}]
  rw [map_pow, semicircularComplexCalculus_coordinate]
  exact pointed_semicircular_power_expectation PUnit.{1} n

theorem tracialSourceSemicircular_zero (τ : FaithfulTracialState C)
    (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C)
    (hj : ∀ a, τ.positiveMap (j a) = semicircleIntervalComplexIntegral a) :
    τ.positiveMap (j semicircleComplexCoordinate) = 0 := by
  simpa only [pow_one, semicircularMoment_one] using tracialSourceSemicircular_moment τ j hj 1

theorem tracialSourceSemicircular_recurrence (τ : FaithfulTracialState C)
    (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C)
    (hj : ∀ a, τ.positiveMap (j a) = semicircleIntervalComplexIntegral a) (n : ℕ) :
    τ.positiveMap ((j semicircleComplexCoordinate) ^ (n + 1)) =
      ∑ r ∈ Finset.range n, τ.positiveMap ((j semicircleComplexCoordinate) ^ r) *
        τ.positiveMap ((j semicircleComplexCoordinate) ^ (n - 1 - r)) := by
  simp only [tracialSourceSemicircular_moment τ j hj]
  cases n with
  | zero => simp only [Nat.zero_add, semicircularMoment_one, Finset.range_zero, Finset.sum_empty]
  | succ n =>
    simpa only [Nat.add_sub_cancel] using semicircularMoment_convolution PUnit.{1} n

end CStarAbsorption
