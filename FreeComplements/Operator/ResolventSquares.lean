import FreeComplements.Operator.ResolventAlgebra

/-! # Separate squared-norm and residual trace identities for C04 -/

namespace FreeComplements
open Complementation CStarAbsorption
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem rectangularResolvent_residual_sq (R : E →L[ℂ] F) (v : F) :
    ‖R (rectangularResolventVector R v) - v‖ ^ 2 =
      (inner ℂ v ((rectangularResolvent R ^ 2) v)).re := by
  rw [rectangularResolvent_residual, norm_neg]
  have he := (rectangularResolvent R).adjoint_inner_right v (rectangularResolvent R v)
  rw [rectangularResolvent_adjoint] at he
  calc
    _ = (inner ℂ (rectangularResolvent R v) (rectangularResolvent R v)).re :=
      norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ = _ := by
      simpa only [pow_two, ContinuousLinearMap.mul_apply] using congrArg Complex.re he.symm

theorem rectangularGram_mul_resolvent_sq (R : E →L[ℂ] F) :
    (R.comp R.adjoint) * rectangularResolvent R ^ 2 =
      rectangularResolvent R - rectangularResolvent R ^ 2 := by
  rw [pow_two, ← mul_assoc, rectangularGram_mul_resolvent, sub_mul, one_mul]

theorem rectangularResolventVector_norm_sq (R : E →L[ℂ] F) (v : F) :
    ‖rectangularResolventVector R v‖ ^ 2 =
      (inner ℂ v (((R.comp R.adjoint) * rectangularResolvent R ^ 2) v)).re := by
  rw [rectangularGram_mul_resolvent_sq, ContinuousLinearMap.sub_apply,
    inner_sub_right, Complex.sub_re]
  have he := rectangularResolvent_energy R v
  rw [rectangularResolvent_residual_sq] at he
  linarith

theorem foxRegularizedVector_residual_sq {n : ℕ} {g : FreeGroup (Fin n)}
    (hg : RootFree g) (j : Fin n) (m : ℕ) :
    ‖foxAmplifyingRow hg j m (foxRegularizedVector hg j m) - groupDelta 1‖ ^ 2 =
      (groupVectorFunctional (rectangularResolvent (foxAmplifyingRow hg j m) ^ 2)).re :=
  rectangularResolvent_residual_sq _ _

theorem foxRegularizedVector_norm_sq {n : ℕ} {g : FreeGroup (Fin n)}
    (hg : RootFree g) (j : Fin n) (m : ℕ) :
    ‖foxRegularizedVector hg j m‖ ^ 2 =
      (groupVectorFunctional
        ((foxAmplifyingRow hg j m).comp (foxAmplifyingRow hg j m).adjoint *
          rectangularResolvent (foxAmplifyingRow hg j m) ^ 2)).re :=
  rectangularResolventVector_norm_sq _ _

end FreeComplements
