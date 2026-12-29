import FreeComplements.Operator.ClosedCutoffBounds

/-! # F02: the exact zero-cutoff kernel projection -/

namespace FreeComplements
open CStarAbsorption Filter
open scoped Topology

theorem closedCutoffScalar_complement_le (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    1 - closedCutoffScalar j 0 x ≤ (j : ℝ) * x := by
  rw [closedCutoffScalar, sub_zero, max_eq_left hx]
  have h := le_max_right (0 : ℝ) (1 - (j : ℝ) * x)
  linarith

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem closedCutoffApprox_complement_le (X : B) (hX : 0 ≤ X) (j : ℕ) :
    1 - closedCutoffApprox X 0 j ≤ (j : ℝ) • X := by
  have hf := closedCutoffScalar_continuous j 0
  have hs : IsSelfAdjoint X := .of_nonneg hX
  have h := cfc_mono (a := X)
    (fun x hx => closedCutoffScalar_complement_le j (spectrum_nonneg_of_nonneg hX hx))
    (continuous_const.sub hf).continuousOn (continuous_const.mul continuous_id).continuousOn
  rw [cfc_sub _ _ _ continuous_const.continuousOn hf.continuousOn,
    cfc_const_one ℝ X hs, cfc_const_mul_id _ _ hs] at h
  exact h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem positiveOperator_apply_zero_of_le (A B : H →L[ℂ] H) (hA : 0 ≤ A) (hAB : A ≤ B)
    (x : H) (hx : B x = 0) : A x = 0 := by
  have hi : (inner ℂ (A x) x).re ≤ 0 := by
    simpa only [hx, inner_zero_left, Complex.zero_re] using operator_quadraticForm_mono A B hAB x
  have hn := (positiveOperator_norm_apply_sq_le A hA x).trans
    (mul_le_mul_of_nonneg_left hi (norm_nonneg A))
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (A x)]

theorem closedCutoffApprox_fixes_kernel (X : H →L[ℂ] H) (hX : 0 ≤ X) (j : ℕ)
    (x : H) (hx : X x = 0) : closedCutoffApprox X 0 j x = x := by
  have hz := positiveOperator_apply_zero_of_le (1 - closedCutoffApprox X 0 j) ((j : ℝ) • X)
    (sub_nonneg.mpr (closedCutoffApprox_le_one X 0 j))
    (closedCutoffApprox_complement_le X hX j) x (by simp only [ContinuousLinearMap.smul_apply,
      hx, smul_zero])
  exact (sub_eq_zero.mp hz).symm

theorem closedCutoffLimit_fixes_kernel (X : H →L[ℂ] H) (hX : 0 ≤ X)
    (x : H) (hx : X x = 0) : closedCutoffLimit X 0 x = x := by
  have ht := (closedCutoffLimit_spec X 0).2.2 x
  simp only [closedCutoffApprox_fixes_kernel X hX _ x hx] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem closedCutoffLimit_zero_range (X : H →L[ℂ] H) (hX : 0 ≤ X) :
    (closedCutoffLimit X 0).range = X.ker := by
  apply le_antisymm (closedCutoffLimit_zero_range_le_ker X hX)
  intro x hx
  exact ⟨x, closedCutoffLimit_fixes_kernel X hX x hx⟩

theorem closedCutoffLimit_zero_eq_kernelProjection (X : H →L[ℂ] H) (hX : 0 ≤ X) :
    closedCutoffLimit X 0 = X.ker.starProjection := by
  apply ContinuousLinearMap.ext
  intro x
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact closedCutoffLimit_zero_range_le_ker X hX ⟨x, rfl⟩
  · intro y hy
    rw [inner_sub_left, ← (closedCutoffLimit X 0).adjoint_inner_right,
      closedCutoffLimit_adjoint, closedCutoffLimit_fixes_kernel X hX y hy, sub_self]

theorem closedCutoffLimit_zero_of_injective (X : H →L[ℂ] H) (hX : 0 ≤ X)
    (hi : Function.Injective X) : closedCutoffLimit X 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  apply hi
  simpa only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.zero_apply, map_zero] using
    congrArg (fun T : H →L[ℂ] H => T x) (closedCutoffLimit_zero_annihilated X hX)

theorem closedCutoffLimit_fixes_kernel_nonneg (X : H →L[ℂ] H) (hX : 0 ≤ X)
    {t : ℝ} (ht : 0 ≤ t) (x : H) (hx : X x = 0) : closedCutoffLimit X t x = x := by
  have hz := positiveOperator_apply_zero_of_le (1 - closedCutoffLimit X t)
    (1 - closedCutoffLimit X 0) (sub_nonneg.mpr (closedCutoffLimit_spec X t).2.1)
    (sub_le_sub_left (closedCutoffLimit_threshold_mono X ht) 1) x
    (by simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      closedCutoffLimit_fixes_kernel X hX x hx, sub_self])
  exact (sub_eq_zero.mp hz).symm

end FreeComplements
