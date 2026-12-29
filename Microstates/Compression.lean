import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Positive operators dominated by an orthogonal projection

The order constraint in Section 2 forces both sides of the operator to be supported
on the projected subspace. The square of the difference with the projection gives
the defect estimate without any trace or dimension assumptions.
-/

namespace Microstates.Compression

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (K : Submodule ℂ H) [K.HasOrthogonalProjection] {A : H →L[ℂ] H}

theorem projection_mul (hA : 0 ≤ A) (hle : A ≤ K.starProjection) :
    K.starProjection * A = A :=
  (isStarProjection_starProjection.mul_right_and_mul_left_of_nonneg_of_le hA hle).2

theorem mul_projection (hA : 0 ≤ A) (hle : A ≤ K.starProjection) :
    A * K.starProjection = A :=
  (isStarProjection_starProjection.mul_right_and_mul_left_of_nonneg_of_le hA hle).1

/-- In particular, if K is the kernel of the relation matrix, each column is in K. -/
theorem range_mem (hA : 0 ≤ A) (hle : A ≤ K.starProjection) (x : H) : A x ∈ K := by
  apply Submodule.starProjection_eq_self_iff.mp
  exact congrArg (fun T : H →L[ℂ] H => T x) (projection_mul K hA hle)

theorem defect_le (hA : 0 ≤ A) (hle : A ≤ K.starProjection) :
    A - star A * A ≤ K.starProjection - A := by
  have h := star_mul_self_nonneg (K.starProjection - A)
  have hp : IsStarProjection K.starProjection := isStarProjection_starProjection
  rw [star_sub, sub_mul, mul_sub, mul_sub, hp.isSelfAdjoint.star_eq,
    hp.isIdempotentElem.eq, projection_mul K hA hle, hA.star_eq, mul_projection K hA hle] at h
  rwa [hA.star_eq, ← sub_nonneg]

/-- The final operator inequality in Lemma 2.5, in the notation of the paper. -/
theorem sub_sq_le (hA : 0 ≤ A) (hle : A ≤ K.starProjection) :
    A - A ^ 2 ≤ K.starProjection - A := by
  simpa only [hA.star_eq, sq] using defect_le K hA hle

/-- Evaluate the defect estimate on a finite family of vectors. Taking the
identity vector in each summand gives the unnormalized trace estimate. -/
theorem sum_defect_le {I : Type*} [Fintype I] (hA : 0 ≤ A) (hle : A ≤ K.starProjection)
    (v : I → H) :
    (∑ i, (inner ℂ (v i) (A (v i))).re) - ∑ i, ‖A (v i)‖ ^ 2 ≤
      (∑ i, (inner ℂ (v i) (K.starProjection (v i))).re) -
        ∑ i, (inner ℂ (v i) (A (v i))).re := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := ((ContinuousLinearMap.le_def _ _).mp (defect_le K hA hle)).re_inner_nonneg_right (v i)
  simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.star_eq_adjoint, inner_sub_right, ContinuousLinearMap.adjoint_inner_right,
    map_sub, inner_self_eq_norm_sq, sub_nonneg] using h

end Microstates.Compression
