import CStarAbsorption.TransformQuadratic

/-! # Uniform integral bounds for the regularized residual -/
namespace CStarAbsorption

open MeasureTheory

theorem semicircleTransform_norm_lt_one (z : ℂ) (hz : 0 < z.im) :
    ‖semicircleTransform z‖ < 1 := by
  obtain ⟨w, hw0, hw, he⟩ := exists_upperHalfPlane_disk_parameter z hz
  rw [semicircleTransform_of_disk_parameter z w hz hw hw0 he]
  exact hw

noncomputable def kernelResidual (t x y : ℝ) : ℝ := t^2/((x-y)^2+t^2)

theorem kernelResidual_nonneg (t x y : ℝ) : 0 ≤ kernelResidual t x y := by
  unfold kernelResidual
  positivity

theorem kernelResidual_le_one (t x y : ℝ) (ht : 0 < t) :
    kernelResidual t x y ≤ 1 := by
  unfold kernelResidual
  apply (div_le_one (by positivity)).mpr
  nlinarith [sq_nonneg (x-y)]

theorem kernelResidual_sq_le (t x y : ℝ) (ht : 0 < t) :
    kernelResidual t x y ^ 2 ≤ kernelResidual t x y := by
  have h := kernelResidual_nonneg t x y
  have h' := kernelResidual_le_one t x y ht
  nlinarith

theorem kernelResidual_continuous (t x : ℝ) (ht : 0 < t) :
    Continuous (kernelResidual t x) := by
  unfold kernelResidual
  exact continuous_const.div (by fun_prop) (fun y => ne_of_gt (by positivity))

theorem kernelResidual_integrable (t x : ℝ) (ht : 0 < t) :
    Integrable (kernelResidual t x) semicircleMeasure := by
  apply Integrable.of_bound (kernelResidual_continuous t x ht).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall (fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (kernelResidual_nonneg t x y)]
    exact kernelResidual_le_one t x y ht)

theorem kernelResidual_sq_integrable (t x : ℝ) (ht : 0 < t) :
    Integrable (fun y => kernelResidual t x y ^ 2) semicircleMeasure := by
  apply Integrable.of_bound ((kernelResidual_continuous t x ht).pow 2).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall (fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (kernelResidual_sq_le t x y ht).trans (kernelResidual_le_one t x y ht))

theorem kernelResidual_resolvent_im (t x y : ℝ) :
    kernelResidual t x y =
      -t * (((x : ℂ)+(t : ℂ)*Complex.I-(y : ℂ))⁻¹).im := by
  rw [Complex.inv_im]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero,
    add_zero, Complex.normSq_apply, Complex.sub_im, Complex.add_im, Complex.mul_im,
    mul_one, zero_add]
  unfold kernelResidual
  ring

theorem kernelResidual_integral (t x : ℝ) (ht : 0 < t) :
    (∫ y, kernelResidual t x y ∂semicircleMeasure) =
      -t * (semicircleTransform ((x : ℂ)+(t : ℂ)*Complex.I)).im := by
  have hz : 0 < ((x : ℂ)+(t : ℂ)*Complex.I).im := by simpa using ht
  have h := Complex.imCLM.integral_comp_comm
    (upperHalfPlane_resolvent_integrable semicircleMeasure _ hz)
  change (∫ y, (((x : ℂ)+(t : ℂ)*Complex.I-(y : ℂ))⁻¹).im
    ∂semicircleMeasure) = (semicircleTransform _).im at h
  simp_rw [kernelResidual_resolvent_im]
  rw [integral_const_mul, h]

theorem kernelResidual_integral_le (t x : ℝ) (ht : 0 < t) :
    (∫ y, kernelResidual t x y ∂semicircleMeasure) ≤ t := by
  rw [kernelResidual_integral t x ht]
  have hz : 0 < ((x : ℂ)+(t : ℂ)*Complex.I).im := by simpa using ht
  have hn := semicircleTransform_norm_lt_one _ hz
  have hi := Complex.abs_im_le_norm (semicircleTransform ((x : ℂ)+(t : ℂ)*Complex.I))
  have ha := neg_le_abs (semicircleTransform ((x : ℂ)+(t : ℂ)*Complex.I)).im
  nlinarith

theorem kernelResidual_sq_integral_le (t x : ℝ) (ht : 0 < t) :
    (∫ y, kernelResidual t x y ^ 2 ∂semicircleMeasure) ≤ t := by
  exact (integral_mono (kernelResidual_sq_integrable t x ht)
    (kernelResidual_integrable t x ht) (fun y => kernelResidual_sq_le t x y ht)).trans
    (kernelResidual_integral_le t x ht)

theorem kernelResidual_symmetric (t x y : ℝ) :
    kernelResidual t x y = kernelResidual t y x := by
  unfold kernelResidual
  rw [sub_sq_comm x y]

theorem kernelResidual_column_sq_integral_le (t y : ℝ) (ht : 0 < t) :
    (∫ x, kernelResidual t x y ^ 2 ∂semicircleMeasure) ≤ t := by
  simp_rw [kernelResidual_symmetric t _ y]
  exact kernelResidual_sq_integral_le t y ht

theorem kernelResidual_row_l2_le (t x : ℝ) (ht : 0 < t) :
    Real.sqrt (∫ y, kernelResidual t x y ^ 2 ∂semicircleMeasure) ≤ Real.sqrt t :=
  Real.sqrt_le_sqrt (kernelResidual_sq_integral_le t x ht)

theorem kernelResidual_column_l2_le (t y : ℝ) (ht : 0 < t) :
    Real.sqrt (∫ x, kernelResidual t x y ^ 2 ∂semicircleMeasure) ≤ Real.sqrt t :=
  Real.sqrt_le_sqrt (kernelResidual_column_sq_integral_le t y ht)

theorem kernelResidual_uniform_small (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      ∀ x : ℝ, Real.sqrt (∫ y, kernelResidual t x y ^ 2 ∂semicircleMeasure) < ε ∧
        Real.sqrt (∫ y, kernelResidual t y x ^ 2 ∂semicircleMeasure) < ε := by
  refine ⟨ε^2, by positivity, ?_⟩
  intro t ht hδ x
  have hs : Real.sqrt t < ε := (Real.sqrt_lt' hε).mpr hδ
  exact ⟨(kernelResidual_row_l2_le t x ht).trans_lt hs,
    (kernelResidual_column_l2_le t x ht).trans_lt hs⟩

end CStarAbsorption
