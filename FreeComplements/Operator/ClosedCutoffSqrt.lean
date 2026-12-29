import FreeComplements.Operator.ClosedCutoffPositivePart
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # F02: square-root composition of the concrete spectral cutoffs -/

namespace FreeComplements
open CStarAbsorption Filter
open scoped Topology

theorem positivePart_square_scalar {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    max (x ^ 2 - t ^ 2) 0 = (x + t) * max (x - t) 0 := by
  by_cases h : x ≤ t
  · rw [max_eq_right (by nlinarith : x ^ 2 - t ^ 2 ≤ 0),
      max_eq_right (sub_nonpos.mpr h), mul_zero]
  · rw [max_eq_left (by nlinarith : 0 ≤ x ^ 2 - t ^ 2),
      max_eq_left (by linarith : 0 ≤ x - t)]
    ring

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem positivePart_square_factor (X : B) (hX : 0 ≤ X) {t : ℝ} (ht : 0 ≤ t) :
    (X ^ 2 - t ^ 2 • (1 : B))⁺ = (X + t • 1) * (X - t • 1)⁺ := by
  have hs : IsSelfAdjoint X := .of_nonneg hX
  have hplus : cfc (fun x : ℝ => x + t) X = X + t • 1 := by
    rw [cfc_add X (fun x : ℝ => x) (fun _ : ℝ => t)
      continuous_id.continuousOn continuous_const.continuousOn,
      cfc_id' ℝ X hs, cfc_const t X hs, Algebra.algebraMap_eq_smul_one]
  have hsq : (X ^ 2 - t ^ 2 • (1 : B))⁺ =
      cfc (fun x : ℝ => max (x ^ 2 - t ^ 2) 0) X := by
    rw [shifted_posPart_eq_cfc (X ^ 2) (hs.pow 2) (t ^ 2)]
    conv_lhs => arg 2; rw [← cfc_pow_id (R := ℝ) X 2 hs]
    rw [← cfc_comp (fun x : ℝ => max (x - t ^ 2) 0) (fun x : ℝ => x ^ 2) X hs]
    rfl
  rw [hsq, ← hplus, shifted_posPart_eq_cfc X hs t,
    ← cfc_mul (fun x : ℝ => x + t) (fun x : ℝ => max (x - t) 0) X
      (continuous_id.add continuous_const).continuousOn
      ((continuous_id.sub continuous_const).max continuous_const).continuousOn]
  exact cfc_congr fun x hx => positivePart_square_scalar
    (spectrum_nonneg_of_nonneg hX hx) ht

theorem positive_shift_isUnit (X : B) (hX : 0 ≤ X) {t : ℝ} (ht : 0 < t) :
    IsUnit (X + t • (1 : B)) :=
  (IsStrictlyPositive.nonneg_add hX
    (IsStrictlyPositive.smul ht (isStrictlyPositive_one (A := B)))).isUnit

theorem sqrt_positivePart_inverse_factor (X : B) (hX : 0 ≤ X) {t : ℝ} (ht : 0 < t) :
    (CFC.sqrt X - t • (1 : B))⁺ =
      Ring.inverse (CFC.sqrt X + t • 1) * (X - t ^ 2 • 1)⁺ := by
  have hs : (CFC.sqrt X) ^ 2 = X := by
    simpa only [pow_two] using CFC.sqrt_mul_sqrt_self X hX
  have hf := positivePart_square_factor (CFC.sqrt X) (CFC.sqrt_nonneg X) ht.le
  rw [hs] at hf
  rw [hf, ← mul_assoc,
    Ring.inverse_mul_cancel _ (positive_shift_isUnit _ (CFC.sqrt_nonneg X) ht), one_mul]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem operator_ker_unit_mul (X Y : H →L[ℂ] H) (hX : IsUnit X) :
    (X * Y).ker = Y.ker := by
  ext x
  change X (Y x) = 0 ↔ Y x = 0
  constructor
  · intro hx
    have hz := congrArg (fun y : H => (↑hX.unit⁻¹ : H →L[ℂ] H) y) hx
    have hu : (↑hX.unit⁻¹ : H →L[ℂ] H) * X = 1 :=
      (congrArg (fun Z : H →L[ℂ] H => (↑hX.unit⁻¹ : H →L[ℂ] H) * Z)
        hX.unit_spec.symm).trans hX.unit.inv_val
    simpa only [← ContinuousLinearMap.mul_apply, ← mul_assoc, hu, one_mul,
      ContinuousLinearMap.one_apply, map_zero] using hz
  · intro hx
    rw [hx, map_zero]

theorem closedCutoffLimit_square (X : H →L[ℂ] H) (hX : 0 ≤ X)
    {t : ℝ} (ht : 0 < t) :
    closedCutoffLimit (X ^ 2) (t ^ 2) = closedCutoffLimit X t := by
  have hs : IsSelfAdjoint X := .of_nonneg hX
  rw [closedCutoffLimit_eq_posPart_kernelProjection _ (hs.pow 2) (t ^ 2),
    closedCutoffLimit_eq_posPart_kernelProjection X hs t]
  apply operator_kernelProjection_eq
  rw [positivePart_square_factor X hX ht.le]
  exact operator_ker_unit_mul _ _ (positive_shift_isUnit X hX ht)

theorem closedCutoffLimit_sqrt (X : H →L[ℂ] H) (hX : 0 ≤ X)
    {t : ℝ} (ht : 0 < t) :
    closedCutoffLimit (CFC.sqrt X) t = closedCutoffLimit X (t ^ 2) := by
  have hs : (CFC.sqrt X) ^ 2 = X := by
    simpa only [pow_two] using CFC.sqrt_mul_sqrt_self X hX
  simpa only [hs] using (closedCutoffLimit_square (CFC.sqrt X) (CFC.sqrt_nonneg X) ht).symm

end FreeComplements
