import Microstates.WickMoments
import CStarAbsorption.FaithfulMomentNorm
import CStarAbsorption.SemicircularComplexCalculus

namespace Microstates.WickNorm
open CStarAbsorption WickChain
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (τ : FaithfulTracialState A) {x : A}

attribute [local instance] listHilbert_nontrivial

theorem bound (sa : IsSelfAdjoint x) (h : Standard τ.positiveMap.toLinearMap x) :
    ‖x‖ ≤ 2 := by
  let a : A := ((2 : ℂ)^2) • (1 : A)
  have ha : 0 ≤ a := by
    have e : a = (1 : A) + 1 + 1 + 1 := by
      unfold a
      rw [show (2 : ℂ)^2 = 1+1+1+1 by norm_num, add_smul, add_smul, add_smul, one_smul]
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg zero_le_one zero_le_one) zero_le_one) zero_le_one
  have eq : ‖a‖ = 2 ^ 2 := by simp [a, norm_smul]
  have le : ‖star x * x‖ ≤ ‖a‖ := by
    apply faithfulState_norm_le_of_moments_le τ a _ ha (star_mul_self_nonneg x)
    intro n
    have he : τ.positiveMap ((star x*x)^n) =
        vacuumFunctional (semicircularOperator PUnit.{1} ^ (2*n)) := by
      rw [sa.star_eq, ← sq, ← pow_mul]
      exact WickMoments.power τ.normalized h _
    rw [he]
    calc
      _ ≤ _ := Complex.re_le_norm _
      _ ≤ _ := vacuumFunctional_norm_le _
      _ ≤ _ := norm_pow_le _ _
      _ ≤ (2 : ℝ) ^ (2*n) := pow_le_pow_left₀ (norm_nonneg _) (semicircularOperator_norm_le _) _
      _ = _ := by
        simp [a, smul_pow, τ.normalized, pow_mul]
        exact (show (((2 : ℂ)^2)^n).re = ((2 : ℝ)^2)^n by norm_cast).symm
  rw [CStarRing.norm_star_mul_self, eq] at le
  nlinarith [norm_nonneg x]

end
end Microstates.WickNorm
