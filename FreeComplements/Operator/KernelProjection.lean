import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # Exact kernel projections from a positive row gap -/
namespace FreeComplements
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

noncomputable def rowKernelProjection (R : E →L[ℂ] F) (B : F →L[ℂ] F) : E →L[ℂ] E :=
  1 - (R.adjoint.comp B).comp R

/-- A right inverse of RR* is self-adjoint, by uniqueness of inverses. -/
theorem rowInverse_adjoint (R : E →L[ℂ] F) (B : F →L[ℂ] F)
    (hRB : (R.comp R.adjoint).comp B = 1) : B.adjoint = B := by
  have hs : B.adjoint.comp (R.comp R.adjoint) = 1 := by
    simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.adjoint_one] using congrArg ContinuousLinearMap.adjoint hRB
  exact left_inv_eq_right_inv hs hRB

/-- The same operator is also a left inverse of RR*. -/
theorem rowInverse_left (R : E →L[ℂ] F) (B : F →L[ℂ] F)
    (hRB : (R.comp R.adjoint).comp B = 1) : B.comp (R.comp R.adjoint) = 1 := by
  simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.adjoint_one, rowInverse_adjoint R B hRB] using
    congrArg ContinuousLinearMap.adjoint hRB

/-- The explicit kernel projection is self-adjoint. -/
theorem rowKernelProjection_adjoint (R : E →L[ℂ] F) (B : F →L[ℂ] F)
    (hRB : (R.comp R.adjoint).comp B = 1) :
    (rowKernelProjection R B).adjoint = rowKernelProjection R B := by
  simp only [rowKernelProjection, map_sub, ContinuousLinearMap.adjoint_one,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    rowInverse_adjoint R B hRB, ContinuousLinearMap.comp_assoc]

/-- The row kills its explicit kernel projection. -/
theorem row_comp_kernelProjection (R : E →L[ℂ] F) (B : F →L[ℂ] F)
    (hRB : (R.comp R.adjoint).comp B = 1) :
    R.comp (rowKernelProjection R B) = 0 := by
  simp only [rowKernelProjection, ContinuousLinearMap.comp_sub,
    ← ContinuousLinearMap.comp_assoc, hRB, ContinuousLinearMap.one_def,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp, sub_self]

/-- The explicit projection kills the range of the row adjoint. -/
theorem rowKernelProjection_comp_adjoint (R : E →L[ℂ] F) (B : F →L[ℂ] F)
    (hRB : (R.comp R.adjoint).comp B = 1) :
    (rowKernelProjection R B).comp R.adjoint = 0 := by
  simp only [rowKernelProjection, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_assoc, rowInverse_left R B hRB, ContinuousLinearMap.one_def,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp, sub_self]

/-- The projection fixes each vector in the row kernel. -/
theorem rowKernelProjection_fix (R : E →L[ℂ] F) (B : F →L[ℂ] F)
    {v : E} (hv : R v = 0) : rowKernelProjection R B v = v := by
  simp only [rowKernelProjection, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply, ContinuousLinearMap.comp_apply, hv, map_zero, sub_zero]

/-- The explicit projection is idempotent. -/
theorem rowKernelProjection_idempotent (R : E →L[ℂ] F) (B : F →L[ℂ] F)
    (hRB : (R.comp R.adjoint).comp B = 1) :
    (rowKernelProjection R B).comp (rowKernelProjection R B) = rowKernelProjection R B := by
  refine ContinuousLinearMap.ext fun v => ?_
  exact rowKernelProjection_fix R B
    (congrArg (fun T : E →L[ℂ] F => T v) (row_comp_kernelProjection R B hRB))

/-- Its actual range equals the row kernel, without taking closure. -/
theorem rowKernelProjection_range (R : E →L[ℂ] F) (B : F →L[ℂ] F)
    (hRB : (R.comp R.adjoint).comp B = 1) :
    Set.range (rowKernelProjection R B) = {v | R v = 0} := by
  refine Set.ext fun v => ⟨?_, ?_⟩
  · rintro ⟨w, rfl⟩
    exact congrArg (fun T : E →L[ℂ] F => T w) (row_comp_kernelProjection R B hRB)
  · exact fun hv => ⟨v, rowKernelProjection_fix R B hv⟩

/-- Its kernel is the actual range of the row adjoint. -/
theorem rowKernelProjection_kernel (R : E →L[ℂ] F) (B : F →L[ℂ] F)
    (hRB : (R.comp R.adjoint).comp B = 1) :
    {v | rowKernelProjection R B v = 0} = Set.range R.adjoint := by
  refine Set.ext fun v => ⟨?_, ?_⟩
  · exact fun hv => ⟨B (R v), (sub_eq_zero.mp hv).symm⟩
  · rintro ⟨w, rfl⟩
    exact congrArg (fun T : F →L[ℂ] E => T w) (rowKernelProjection_comp_adjoint R B hRB)

/-- The adjoint-inverse composition is an exact right inverse of the row. -/
theorem row_adjoint_inverse_right (R : E →L[ℂ] F) (B : F →L[ℂ] F)
    (hRB : (R.comp R.adjoint).comp B = 1) : R.comp (R.adjoint.comp B) = 1 := by
  simpa only [← ContinuousLinearMap.comp_assoc] using hRB

/-- The positive operator gap proves invertibility, rather than assuming it. -/
theorem rowLaplacian_isUnit_of_gap (R : E →L[ℂ] F) {μ : ℝ} (hμ : 0 < μ)
    (hgap : μ • (1 : F →L[ℂ] F) ≤ R.comp R.adjoint) : IsUnit (R.comp R.adjoint) := by
  exact CStarAlgebra.isUnit_of_le _ hgap (IsStrictlyPositive.smul hμ isStrictlyPositive_one)

/-- The complementary projection has the stated adjoint-inverse-row formula. -/
theorem rowKernelProjection_complement (R : E →L[ℂ] F) (B : F →L[ℂ] F) :
    1 - rowKernelProjection R B = (R.adjoint.comp B).comp R := by
  simp only [rowKernelProjection, sub_sub_cancel]

/-- All source projection identities follow from the positive gap alone. -/
theorem exists_gap_kernelProjection (R : E →L[ℂ] F) {μ : ℝ} (hμ : 0 < μ)
    (hgap : μ • (1 : F →L[ℂ] F) ≤ R.comp R.adjoint) :
    ∃ B : F →L[ℂ] F,
      (R.comp R.adjoint).comp B = 1 ∧ B.comp (R.comp R.adjoint) = 1 ∧
      B.adjoint = B ∧ R.comp (R.adjoint.comp B) = 1 ∧
      (rowKernelProjection R B).adjoint = rowKernelProjection R B ∧
      (rowKernelProjection R B).comp (rowKernelProjection R B) = rowKernelProjection R B ∧
      R.comp (rowKernelProjection R B) = 0 ∧
      Set.range (rowKernelProjection R B) = {v | R v = 0} ∧
      {v | rowKernelProjection R B v = 0} = Set.range R.adjoint := by
  obtain ⟨B, hB, hB'⟩ := isUnit_iff_exists.mp (rowLaplacian_isUnit_of_gap R hμ hgap)
  exact ⟨B, hB, hB', rowInverse_adjoint R B hB, row_adjoint_inverse_right R B hB,
    rowKernelProjection_adjoint R B hB, rowKernelProjection_idempotent R B hB,
    row_comp_kernelProjection R B hB, rowKernelProjection_range R B hB,
    rowKernelProjection_kernel R B hB⟩
end FreeComplements
