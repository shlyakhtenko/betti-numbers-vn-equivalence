import FreeComplements.Operator.NeumannGap
import FreeComplements.Operator.KernelProjection

/-!
# Geometrically decaying vector series for a row and its kernel projection

For `L = R R*`, map the operator Neumann series through evaluation and `R*`.
The projection series has initial term `v` and subsequent terms `-R* B^ν R v / Λ`.
These are the analytic formulas and estimates of blueprint G11; finite word
support and reality are separate obligations.
-/

namespace FreeComplements

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

noncomputable def rowNeumannTerm (R : E →L[ℂ] F) (μ : ℝ) (f : F) (ν : ℕ) : E :=
  (gapNeumannScale (R.comp R.adjoint) μ)⁻¹ •
    R.adjoint ((gapNeumannStep (R.comp R.adjoint)
      (gapNeumannScale (R.comp R.adjoint) μ) ^ ν) f)

theorem rowNeumann_hasSum (R : E →L[ℂ] F) {μ : ℝ} (hμ : 0 < μ)
    (hgap : μ • (1 : F →L[ℂ] F) ≤ R.comp R.adjoint) (f : F) :
    HasSum (rowNeumannTerm R μ f)
      (R.adjoint (gapNeumannInverse (R.comp R.adjoint) μ f)) := by
  have hs := (gapNeumannInverse_hasSum (R.comp R.adjoint) hμ hgap).mapL
    (R.adjoint.comp (ContinuousLinearMap.apply ℂ F f))
  simpa only [rowNeumannTerm, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.map_smul_of_tower] using hs

theorem rowProjectionNeumann_hasSum (R : E →L[ℂ] F) {μ : ℝ} (hμ : 0 < μ)
    (hgap : μ • (1 : F →L[ℂ] F) ≤ R.comp R.adjoint) (v : E) :
    HasSum (rowNeumannTerm R μ (R v))
      (v - rowKernelProjection R (gapNeumannInverse (R.comp R.adjoint) μ) v) := by
  simpa only [rowKernelProjection, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply, ContinuousLinearMap.comp_apply, sub_sub_cancel] using
    rowNeumann_hasSum R hμ hgap (R v)

theorem rowNeumannTerm_norm_le (R : E →L[ℂ] F) {μ : ℝ} (hμ : 0 < μ)
    (hgap : μ • (1 : F →L[ℂ] F) ≤ R.comp R.adjoint) (f : F) (ν : ℕ) :
    ‖rowNeumannTerm R μ f ν‖ ≤
      (gapNeumannScale (R.comp R.adjoint) μ)⁻¹ * ‖R‖ * ‖f‖ *
        gapNeumannRate (R.comp R.adjoint) μ ^ ν := by
  have hp := gapNeumannStep_pow_norm_le (R.comp R.adjoint) hμ hgap ν
  have hf := (gapNeumannStep (R.comp R.adjoint)
    (gapNeumannScale (R.comp R.adjoint) μ) ^ ν).le_opNorm f
  have hr := (R.adjoint.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hf.trans (mul_le_mul_of_nonneg_right hp (norm_nonneg f)))
      (norm_nonneg R.adjoint))
  simpa only [rowNeumannTerm, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (gapNeumannScale_bounds (R.comp R.adjoint) hμ).1),
    ContinuousLinearMap.adjoint.norm_map, mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul_of_nonneg_left hr
      (inv_nonneg.mpr (gapNeumannScale_bounds (R.comp R.adjoint) hμ).1.le)

theorem rowProjectionNeumannTerm_norm_le (R : E →L[ℂ] F) {μ : ℝ} (hμ : 0 < μ)
    (hgap : μ • (1 : F →L[ℂ] F) ≤ R.comp R.adjoint) (v : E) (ν : ℕ) :
    ‖rowNeumannTerm R μ (R v) ν‖ ≤
      (gapNeumannScale (R.comp R.adjoint) μ)⁻¹ * ‖R‖ ^ 2 * ‖v‖ *
        gapNeumannRate (R.comp R.adjoint) μ ^ ν := by
  refine (rowNeumannTerm_norm_le R hμ hgap (R v) ν).trans ?_
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (R.le_opNorm v)
      (mul_nonneg (inv_nonneg.mpr (gapNeumannScale_bounds (R.comp R.adjoint) hμ).1.le)
        (norm_nonneg R)))
    (pow_nonneg (gapNeumannRate_bounds (R.comp R.adjoint) hμ).1.le ν)
  simpa only [pow_two, mul_assoc] using h

noncomputable def rowProjectionSeriesTerm (R : E →L[ℂ] F) (μ : ℝ) (v : E) : ℕ → E
  | 0 => v
  | ν + 1 => -rowNeumannTerm R μ (R v) ν

theorem rowProjectionSeries_hasSum (R : E →L[ℂ] F) {μ : ℝ} (hμ : 0 < μ)
    (hgap : μ • (1 : F →L[ℂ] F) ≤ R.comp R.adjoint) (v : E) :
    HasSum (rowProjectionSeriesTerm R μ v)
      (rowKernelProjection R (gapNeumannInverse (R.comp R.adjoint) μ) v) := by
  apply (hasSum_nat_add_iff' 1).mp
  simpa only [rowProjectionSeriesTerm, Finset.sum_range_one, neg_sub] using
    (rowProjectionNeumann_hasSum R hμ hgap v).neg

noncomputable def rowProjectionSeriesConstant (R : E →L[ℂ] F) (μ : ℝ) (v : E) : ℝ :=
  ‖v‖ + ((gapNeumannScale (R.comp R.adjoint) μ)⁻¹ * ‖R‖ ^ 2 * ‖v‖) /
    gapNeumannRate (R.comp R.adjoint) μ

theorem rowProjectionSeriesConstant_nonneg (R : E →L[ℂ] F) {μ : ℝ}
    (hμ : 0 < μ) (v : E) : 0 ≤ rowProjectionSeriesConstant R μ v := by
  exact add_nonneg (norm_nonneg v) (div_nonneg
    (mul_nonneg (mul_nonneg
      (inv_nonneg.mpr (gapNeumannScale_bounds (R.comp R.adjoint) hμ).1.le)
      (sq_nonneg ‖R‖)) (norm_nonneg v))
    (gapNeumannRate_bounds (R.comp R.adjoint) hμ).1.le)

theorem rowProjectionSeries_norm_le (R : E →L[ℂ] F) {μ : ℝ} (hμ : 0 < μ)
    (hgap : μ • (1 : F →L[ℂ] F) ≤ R.comp R.adjoint) (v : E) (ν : ℕ) :
    ‖rowProjectionSeriesTerm R μ v ν‖ ≤ rowProjectionSeriesConstant R μ v *
      gapNeumannRate (R.comp R.adjoint) μ ^ ν := by
  cases ν with
  | zero =>
    simp only [rowProjectionSeriesTerm, pow_zero, mul_one, rowProjectionSeriesConstant,
      le_add_iff_nonneg_right]
    exact div_nonneg (mul_nonneg (mul_nonneg
      (inv_nonneg.mpr (gapNeumannScale_bounds (R.comp R.adjoint) hμ).1.le)
      (sq_nonneg ‖R‖)) (norm_nonneg v))
      (gapNeumannRate_bounds (R.comp R.adjoint) hμ).1.le
  | succ ν =>
    have hb := rowProjectionNeumannTerm_norm_le R hμ hgap v ν
    have he : rowProjectionSeriesConstant R μ v * gapNeumannRate (R.comp R.adjoint) μ =
        ‖v‖ * gapNeumannRate (R.comp R.adjoint) μ +
          (gapNeumannScale (R.comp R.adjoint) μ)⁻¹ * ‖R‖ ^ 2 * ‖v‖ := by
      simp only [rowProjectionSeriesConstant, add_mul,
        div_mul_cancel₀ _ (gapNeumannRate_bounds (R.comp R.adjoint) hμ).1.ne']
    have hc : (gapNeumannScale (R.comp R.adjoint) μ)⁻¹ * ‖R‖ ^ 2 * ‖v‖ ≤
        rowProjectionSeriesConstant R μ v * gapNeumannRate (R.comp R.adjoint) μ := by
      rw [he]
      exact le_add_of_nonneg_left
        (mul_nonneg (norm_nonneg v) (gapNeumannRate_bounds (R.comp R.adjoint) hμ).1.le)
    simpa only [rowProjectionSeriesTerm, norm_neg, pow_succ, mul_assoc, mul_comm,
      mul_left_comm] using hb.trans (mul_le_mul_of_nonneg_right hc
        (pow_nonneg (gapNeumannRate_bounds (R.comp R.adjoint) hμ).1.le ν))

end FreeComplements
