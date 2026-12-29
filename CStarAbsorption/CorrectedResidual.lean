import CStarAbsorption.KernelResidual

/-! # Small row and column errors for the exactly corrected kernel -/
namespace CStarAbsorption

open MeasureTheory

noncomputable def correctedResidual (t x y : ℝ) : ℝ :=
  (x-y)*correctedKernel t (kernelMarginalDefect semicircleMeasure t) x y - 1

theorem correctedResidual_symmetric (t x y : ℝ) :
    correctedResidual t y x = correctedResidual t x y := by
  unfold correctedResidual
  rw [correctedKernel_antisymmetric]
  ring

theorem correctedResidual_continuous (t x : ℝ) (ht : 0 < t) :
    Continuous (correctedResidual t x) := by
  have h := (semicircle_correctedKernel_continuous t ht).comp
    ((continuous_const (y := x)).prodMk continuous_id)
  exact ((continuous_const.sub continuous_id).mul h).sub continuous_const

theorem correctedResidual_sq_bound (t x y : ℝ) (ht : 0 < t)
    (hx : x ∈ Set.Icc (-2 : ℝ) 2) (hy : y ∈ Set.Icc (-2 : ℝ) 2) :
    correctedResidual t x y ^ 2 ≤ 2*kernelResidual t x y ^ 2+64*t := by
  have hc := kernelMarginalCorrection_abs_le t x y ht hx hy
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 2*t)
  have hc2 : ((x-y)*(kernelMarginalDefect semicircleMeasure t x -
      kernelMarginalDefect semicircleMeasure t y)/2)^2 ≤ 32*t := by
    have h := mul_self_le_mul_self (abs_nonneg _) hc
    rw [← pow_two, sq_abs] at h
    nlinarith
  rw [correctedResidual, correctedKernel_residual t _ x y ht]
  rw [neg_div]
  change (-kernelResidual t x y + _ )^2 ≤ _
  nlinarith [sq_nonneg (kernelResidual t x y +
    (x-y)*(kernelMarginalDefect semicircleMeasure t x -
      kernelMarginalDefect semicircleMeasure t y)/2)]

theorem correctedResidual_sq_integrable (t x : ℝ) (ht : 0 < t)
    (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    Integrable (fun y => correctedResidual t x y ^ 2) semicircleMeasure := by
  apply Integrable.of_bound ((correctedResidual_continuous t x ht).pow 2).aestronglyMeasurable
    (2+64*t)
  filter_upwards [semicircleMeasure_ae_bounds] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h := correctedResidual_sq_bound t x y ht hx hy
  have hr := (kernelResidual_sq_le t x y ht).trans (kernelResidual_le_one t x y ht)
  linarith

theorem correctedResidual_row_sq_integral_le (t x : ℝ) (ht : 0 < t)
    (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    (∫ y, correctedResidual t x y ^ 2 ∂semicircleMeasure) ≤ 66*t := by
  have hi : Integrable (fun y => 2*kernelResidual t x y ^ 2+64*t) semicircleMeasure :=
    ((kernelResidual_sq_integrable t x ht).const_mul 2).add (integrable_const _)
  have h := integral_mono_ae (correctedResidual_sq_integrable t x ht hx) hi
    (semicircleMeasure_ae_bounds.mono (fun y hy => correctedResidual_sq_bound t x y ht hx hy))
  rw [integral_add ((kernelResidual_sq_integrable t x ht).const_mul 2) (integrable_const _),
    integral_const_mul, integral_const] at h
  simp only [probReal_univ, smul_eq_mul, one_mul] at h
  linarith [kernelResidual_sq_integral_le t x ht]

theorem correctedResidual_column_sq_integral_le (t y : ℝ) (ht : 0 < t)
    (hy : y ∈ Set.Icc (-2 : ℝ) 2) :
    (∫ x, correctedResidual t x y ^ 2 ∂semicircleMeasure) ≤ 66*t := by
  simp_rw [correctedResidual_symmetric t y]
  exact correctedResidual_row_sq_integral_le t y ht hy

theorem correctedResidual_uniform_small (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      ∀ x ∈ Set.Icc (-2 : ℝ) 2,
        Real.sqrt (∫ y, correctedResidual t x y ^ 2 ∂semicircleMeasure) < ε ∧
        Real.sqrt (∫ y, correctedResidual t y x ^ 2 ∂semicircleMeasure) < ε := by
  refine ⟨ε^2/66, by positivity, ?_⟩
  intro t ht hδ x hx
  have hs : Real.sqrt (66*t) < ε := (Real.sqrt_lt' hε).mpr (by linarith)
  exact ⟨(Real.sqrt_le_sqrt (correctedResidual_row_sq_integral_le t x ht hx)).trans_lt hs,
    (Real.sqrt_le_sqrt (correctedResidual_column_sq_integral_le t x ht hx)).trans_lt hs⟩

/-- Continuous antisymmetric kernels with exact marginal and arbitrarily small row/column errors. -/
theorem exists_continuous_corrected_kernel (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℝ → ℝ → ℝ, Continuous (Function.uncurry q) ∧
      (∀ x y, q y x = -q x y) ∧
      (∀ x, 2*(∫ y, q x y ∂semicircleMeasure) = x) ∧
      ∀ x ∈ Set.Icc (-2 : ℝ) 2,
        Real.sqrt (∫ y, ((x-y)*q x y-1)^2 ∂semicircleMeasure) < ε ∧
        Real.sqrt (∫ y, ((y-x)*q y x-1)^2 ∂semicircleMeasure) < ε := by
  obtain ⟨δ, hδ, hs⟩ := correctedResidual_uniform_small ε hε
  have ht : 0 < δ/2 := by positivity
  refine ⟨correctedKernel (δ/2) (kernelMarginalDefect semicircleMeasure (δ/2)),
    semicircle_correctedKernel_continuous _ ht, ?_, ?_, ?_⟩
  · exact correctedKernel_antisymmetric _ _
  · exact semicircle_correctedKernel_exact_marginal _ ht
  · exact hs _ ht (by linarith)

end CStarAbsorption
