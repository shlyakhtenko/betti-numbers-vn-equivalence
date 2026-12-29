import FreeComplements.Operator.ClosedCutoffOperator

/-! # F02 operator spectral bounds and zero-cutoff annihilation -/

namespace FreeComplements
open CStarAbsorption Filter
open scoped Topology
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem closedCutoffApprox_mul_upper (X : B) (hX : 0 ≤ X) (t : ℝ) {j : ℕ} (hj : 0 < j) :
    X * closedCutoffApprox X t j ≤ (t + 1 / (j : ℝ)) • closedCutoffApprox X t j := by
  have hf := closedCutoffScalar_continuous j t
  have hs : IsSelfAdjoint X := .of_nonneg hX
  have h := cfc_mono (a := X) (fun x _ => closedCutoffScalar_mul_upper hj t x)
    (continuous_id.mul hf).continuousOn (continuous_const.mul hf).continuousOn
  rw [cfc_mul (fun x : ℝ => x) (closedCutoffScalar j t) X
      continuous_id.continuousOn hf.continuousOn,
    cfc_id' ℝ X hs, cfc_const_mul _ _ _ hf.continuousOn] at h
  exact h

theorem closedCutoffApprox_complement_lower (X : B) (hX : 0 ≤ X) {t : ℝ} (ht : 0 ≤ t)
    (j : ℕ) : t • (1 - closedCutoffApprox X t j) ≤ X := by
  have hf := closedCutoffScalar_continuous j t
  have hs : IsSelfAdjoint X := .of_nonneg hX
  have h := cfc_mono (a := X)
    (fun x hx => closedCutoffScalar_complement_lower j ht (spectrum_nonneg_of_nonneg hX hx))
    (continuous_const.mul (continuous_const.sub hf)).continuousOn continuous_id.continuousOn
  rw [cfc_const_mul _ _ _ (continuous_const.sub hf).continuousOn,
    cfc_sub _ _ _ continuous_const.continuousOn hf.continuousOn,
    cfc_const_one ℝ X hs, cfc_id' ℝ X hs] at h
  exact h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem closedCutoffLimit_complement_lower (X : H →L[ℂ] H) (hX : 0 ≤ X)
    {t : ℝ} (ht : 0 ≤ t) : t • (1 - closedCutoffLimit X t) ≤ X := by
  apply strong_limit_le (fun j => t • (1 - closedCutoffApprox X t j)) _ X atTop
    (Eventually.of_forall (closedCutoffApprox_complement_lower X hX ht))
  intro x
  simpa only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply] using
    ((tendsto_const_nhds (x := x)).sub ((closedCutoffLimit_spec X t).2.2 x)).const_smul t

theorem closedCutoffLimit_mul_upper (X : H →L[ℂ] H) (hX : 0 ≤ X) (t : ℝ) :
    X * closedCutoffLimit X t ≤ t • closedCutoffLimit X t := by
  apply sub_nonneg.mp
  apply strong_limit_nonneg
    (fun j : ℕ => (t + 1 / (j : ℝ)) • closedCutoffApprox X t j - X * closedCutoffApprox X t j)
    _ atTop
  · exact (eventually_ge_atTop 1).mono fun j hj =>
      sub_nonneg.mpr (closedCutoffApprox_mul_upper X hX t hj)
  · intro x
    have hs : Tendsto (fun j : ℕ => t + 1 / (j : ℝ)) atTop (𝓝 t) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := t)).add tendsto_one_div_atTop_nhds_zero_nat
    have hv := (closedCutoffLimit_spec X t).2.2 x
    simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.mul_apply] using
      (hs.smul hv).sub (X.continuous.continuousAt.tendsto.comp hv)

theorem closedCutoffLimit_zero_annihilated (X : H →L[ℂ] H) (hX : 0 ≤ X) :
    X * closedCutoffLimit X 0 = 0 := by
  apply le_antisymm
  · simpa only [zero_smul] using closedCutoffLimit_mul_upper X hX 0
  · exact Commute.mul_nonneg hX (closedCutoffLimit_spec X 0).1
      (closedCutoffLimit_commute X 0).symm

theorem closedCutoffLimit_zero_range_le_ker (X : H →L[ℂ] H) (hX : 0 ≤ X) :
    (closedCutoffLimit X 0).range ≤ X.ker := by
  rintro _ ⟨x, rfl⟩
  exact congrArg (fun T : H →L[ℂ] H => T x) (closedCutoffLimit_zero_annihilated X hX)

end FreeComplements
