import CStarAbsorption.RegularizedKernel
import CStarAbsorption.SemicircularCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Basic

/-! # The upper-half-plane semicircle transform and its real marginal -/
namespace CStarAbsorption
open MeasureTheory

noncomputable def semicircleTransform (z : ℂ) : ℂ :=
  ∫ y : ℝ, (z-(y : ℂ))⁻¹ ∂semicircleMeasure

theorem upperHalfPlane_sub_real_ne_zero (z : ℂ) (hz : 0 < z.im) (y : ℝ) :
    z-(y : ℂ) ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at hi
  linarith

theorem upperHalfPlane_resolvent_norm_le (z : ℂ) (hz : 0 < z.im) (y : ℝ) :
    ‖(z-(y : ℂ))⁻¹‖ ≤ z.im⁻¹ := by
  rw [norm_inv]
  apply inv_anti₀ hz
  have h := Complex.abs_im_le_norm (z-(y : ℂ))
  simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero, abs_of_pos hz] using h

theorem upperHalfPlane_resolvent_continuous (z : ℂ) (hz : 0 < z.im) :
    Continuous (fun y : ℝ => (z-(y : ℂ))⁻¹) := by
  exact (continuous_const.sub Complex.continuous_ofReal).inv₀
    (upperHalfPlane_sub_real_ne_zero z hz)

theorem upperHalfPlane_resolvent_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (z : ℂ) (hz : 0 < z.im) : Integrable (fun y : ℝ => (z-(y : ℂ))⁻¹) μ := by
  apply Integrable.of_bound (upperHalfPlane_resolvent_continuous z hz).aestronglyMeasurable (z.im⁻¹)
  exact Filter.Eventually.of_forall (upperHalfPlane_resolvent_norm_le z hz)

theorem upperHalfPlane_resolvent_real (x t y : ℝ) :
    (((x : ℂ) + (t : ℂ)*Complex.I - (y : ℂ))⁻¹).re = regularizedKernel t x y := by
  rw [Complex.inv_re]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero,
    add_zero, Complex.normSq_apply, Complex.sub_im, Complex.add_im, Complex.mul_im,
    mul_one, zero_add]
  unfold regularizedKernel
  congr 1
  ring

theorem semicircleTransform_re (x t : ℝ) (ht : 0 < t) :
    (semicircleTransform ((x : ℂ)+(t : ℂ)*Complex.I)).re =
      ∫ y, regularizedKernel t x y ∂semicircleMeasure := by
  have hz : 0 < ((x : ℂ)+(t : ℂ)*Complex.I).im := by simpa using ht
  have h := Complex.reCLM.integral_comp_comm
    (upperHalfPlane_resolvent_integrable semicircleMeasure _ hz)
  change (∫ y, (((x : ℂ)+(t : ℂ)*Complex.I-(y : ℂ))⁻¹).re ∂semicircleMeasure) = _ at h
  simpa only [upperHalfPlane_resolvent_real, semicircleTransform] using h.symm

theorem kernelMarginalDefect_transform (x t : ℝ) (ht : 0 < t) :
    kernelMarginalDefect semicircleMeasure t x =
      x - 2*(semicircleTransform ((x : ℂ)+(t : ℂ)*Complex.I)).re := by
  rw [semicircleTransform_re x t ht]
  rfl

theorem upperHalfPlane_resolvent_sub_norm_le (z w : ℂ) (hz : 0 < z.im)
    (hw : 0 < w.im) (y : ℝ) :
    ‖(z-(y : ℂ))⁻¹-(w-(y : ℂ))⁻¹‖ ≤ ‖z-w‖*z.im⁻¹*w.im⁻¹ := by
  have he : (z-(y : ℂ))⁻¹-(w-(y : ℂ))⁻¹ =
      (w-z)*(z-(y : ℂ))⁻¹*(w-(y : ℂ))⁻¹ := by
    field_simp [upperHalfPlane_sub_real_ne_zero z hz y, upperHalfPlane_sub_real_ne_zero w hw y]
    ring
  rw [he, norm_mul, norm_mul, norm_sub_rev w z]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (upperHalfPlane_resolvent_norm_le z hz y)
    (norm_nonneg _)) (upperHalfPlane_resolvent_norm_le w hw y)
    (norm_nonneg _) (by positivity)

theorem semicircleTransform_sub_norm_le (z w : ℂ) (hz : 0 < z.im) (hw : 0 < w.im) :
    ‖semicircleTransform z-semicircleTransform w‖ ≤ ‖z-w‖*z.im⁻¹*w.im⁻¹ := by
  rw [semicircleTransform, semicircleTransform, ← integral_sub
    (upperHalfPlane_resolvent_integrable semicircleMeasure z hz)
    (upperHalfPlane_resolvent_integrable semicircleMeasure w hw)]
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
    (μ := semicircleMeasure) (Filter.Eventually.of_forall
      (upperHalfPlane_resolvent_sub_norm_le z w hz hw))

theorem semicircleTransform_horizontal_lipschitz (t : ℝ) (ht : 0 < t) :
    LipschitzWith ⟨t⁻¹*t⁻¹, by positivity⟩
      (fun x : ℝ => semicircleTransform ((x : ℂ)+(t : ℂ)*Complex.I)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  have hx : 0 < ((x : ℂ)+(t : ℂ)*Complex.I).im := by simpa using ht
  have hy : 0 < ((y : ℂ)+(t : ℂ)*Complex.I).im := by simpa using ht
  have h := semicircleTransform_sub_norm_le _ _ hx hy
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add,
    add_sub_add_right_eq_sub, ← Complex.ofReal_sub, Complex.norm_real] at h
  simpa only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_mk, mul_assoc, mul_comm, mul_left_comm] using h

theorem kernelMarginalDefect_continuous (t : ℝ) (ht : 0 < t) :
    Continuous (kernelMarginalDefect semicircleMeasure t) := by
  have h := continuous_id.sub
    ((continuous_const (y := (2 : ℝ))).mul (Complex.continuous_re.comp
      (semicircleTransform_horizontal_lipschitz t ht).continuous))
  exact h.congr (fun x => (kernelMarginalDefect_transform x t ht).symm)

theorem semicircle_coordinate_integrable : Integrable (fun x : ℝ => x) semicircleMeasure := by
  apply Integrable.of_bound continuous_id.aestronglyMeasurable 2
  filter_upwards [semicircleMeasure_ae_bounds] with x hx
  exact abs_le.mpr hx

open Complementation in
theorem semicircle_coordinate_centered : (∫ x : ℝ, x ∂semicircleMeasure) = 0 := by
  have h := real_polynomial_vacuum_angular (G := Unit) (Polynomial.X : Polynomial ℝ)
  simp only [Polynomial.aeval_X, Polynomial.eval_X] at h
  have hi := integral_semicircleMeasure_real (fun x : ℝ => x) continuous_id
  rw [← hi] at h
  have hv : vacuumFunctional (semicircularOperator Unit) = 0 := by
    simpa only [semicircularMoment, pow_one] using semicircularMoment_one Unit
  exact_mod_cast h.symm.trans hv

theorem semicircle_correctedKernel_continuous (t : ℝ) (ht : 0 < t) :
    Continuous (fun z : ℝ × ℝ =>
      correctedKernel t (kernelMarginalDefect semicircleMeasure t) z.1 z.2) :=
  correctedKernel_continuous t ht _ (kernelMarginalDefect_continuous t ht)

theorem semicircle_correctedKernel_exact_marginal (t : ℝ) (ht : 0 < t) (x : ℝ) :
    2*(∫ y, correctedKernel t (kernelMarginalDefect semicircleMeasure t) x y ∂semicircleMeasure) = x :=
  correctedKernel_exact_marginal semicircleMeasure t ht semicircle_coordinate_integrable
    semicircle_coordinate_centered x

end CStarAbsorption
