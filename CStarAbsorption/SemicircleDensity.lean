import CStarAbsorption.SemicircularIntegral
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # The square-root density of the angular semicircle measure -/

namespace CStarAbsorption

open MeasureTheory

noncomputable def semicircleDensity (x : ℝ) : ℝ :=
  Real.sqrt (4 - x ^ 2) / (2 * Real.pi)

theorem semicircleDensity_nonneg (x : ℝ) : 0 ≤ semicircleDensity x := by
  unfold semicircleDensity
  positivity

theorem continuous_semicircleDensity : Continuous semicircleDensity := by
  unfold semicircleDensity
  fun_prop

theorem semicircleDensity_cos (θ : ℝ) (hθ : θ ∈ Set.Icc 0 Real.pi) :
    semicircleDensity (2 * Real.cos θ) = Real.sin θ / Real.pi := by
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have heq : 4 - (2 * Real.cos θ) ^ 2 = (2 * Real.sin θ) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [semicircleDensity, heq, Real.sqrt_sq (by positivity)]
  field_simp

theorem semicircle_density_change_variables (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ θ in (0 : ℝ)..Real.pi, semicircleAngleWeight θ * f (2 * Real.cos θ)) =
      ∫ x in (-2 : ℝ)..2, f x * semicircleDensity x := by
  have h := intervalIntegral.integral_comp_mul_deriv
    (a := 0) (b := Real.pi) (f := fun θ => 2 * Real.cos θ)
    (f' := fun θ => -(2 * Real.sin θ)) (g := fun x => f x * semicircleDensity x)
    (fun θ _ => by simpa using (Real.hasDerivAt_cos θ).const_mul 2)
    (by fun_prop) (hf.mul continuous_semicircleDensity)
  simp only [Real.cos_zero, Real.cos_pi, mul_one, mul_neg, Function.comp_apply] at h
  calc
    _ = -(∫ θ in (0 : ℝ)..Real.pi,
        (f (2 * Real.cos θ) * semicircleDensity (2 * Real.cos θ)) *
          -(2 * Real.sin θ)) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro θ hθ
      dsimp only
      rw [semicircleDensity_cos θ (by
        simpa only [Set.uIcc_of_le Real.pi_pos.le] using hθ), semicircleAngleWeight]
      ring
    _ = -(∫ x in (2 : ℝ)..-2, f x * semicircleDensity x) := by
      simpa only [mul_neg] using congrArg Neg.neg h
    _ = _ := by rw [intervalIntegral.integral_symm, neg_neg]

theorem integral_semicircleDensity :
    (∫ x in (-2 : ℝ)..2, semicircleDensity x) = 1 := by
  have h := semicircle_density_change_variables (fun _ => 1) continuous_const
  simpa only [mul_one, one_mul, integral_semicircleAngleWeight] using h.symm

theorem integrable_semicircleDensity :
    Integrable semicircleDensity (volume.restrict (Set.Ioc (-2) 2)) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-2 : ℝ) ≤ 2)).mp
    (continuous_semicircleDensity.intervalIntegrable _ _)

noncomputable def semicircleDensityMeasure : Measure ℝ :=
  (volume.restrict (Set.Ioc (-2) 2)).withDensity
    (fun x => ENNReal.ofReal (semicircleDensity x))

theorem semicircleDensityMeasure_probability : IsProbabilityMeasure semicircleDensityMeasure where
  measure_univ := by
    simp only [semicircleDensityMeasure, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_semicircleDensity
      (Filter.Eventually.of_forall semicircleDensity_nonneg)]
    rw [← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2),
      integral_semicircleDensity]
    exact ENNReal.ofReal_one

attribute [instance] semicircleDensityMeasure_probability

theorem integral_semicircleDensityMeasure (f : ℝ → ℝ) :
    (∫ x, f x ∂semicircleDensityMeasure) =
      ∫ x in (-2 : ℝ)..2, f x * semicircleDensity x := by
  have hw : Measurable (fun x => ENNReal.ofReal (semicircleDensity x)) :=
    ENNReal.measurable_ofReal.comp continuous_semicircleDensity.measurable
  rw [semicircleDensityMeasure, integral_withDensity_eq_integral_toReal_smul hw
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (semicircleDensity_nonneg _), smul_eq_mul]
  rw [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
  congr 1
  ext x
  exact mul_comm _ _

theorem integral_semicircleMeasure_real (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x, f x ∂semicircleMeasure) =
      ∫ θ in (0 : ℝ)..Real.pi, semicircleAngleWeight θ * f (2 * Real.cos θ) := by
  have hw : Measurable (fun θ => ENNReal.ofReal (semicircleAngleWeight θ)) :=
    ENNReal.measurable_ofReal.comp continuous_semicircleAngleWeight.measurable
  rw [semicircleMeasure, integral_map (by fun_prop) hf.aestronglyMeasurable,
    semicircleAngleMeasure, integral_withDensity_eq_integral_toReal_smul hw
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (semicircleAngleWeight_nonneg _), smul_eq_mul]
  exact (intervalIntegral.integral_of_le Real.pi_pos.le).symm

/-- Equality of the angular law and the usual square-root density as measures. -/
theorem semicircleMeasure_eq_density : semicircleMeasure = semicircleDensityMeasure := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_semicircleMeasure_real f f.continuous, integral_semicircleDensityMeasure]
  exact semicircle_density_change_variables f f.continuous

theorem polynomial_vacuum_density_integral {G : Type*} [One G] (p : Polynomial ℂ) :
    vacuumFunctional (Polynomial.aeval (semicircularOperator G) p) =
      ∫ x in (-2 : ℝ)..2, (Real.sqrt (4 - x ^ 2) / (2 * Real.pi)) • p.eval (x : ℂ) := by
  rw [polynomial_vacuum_semicircleMeasure, semicircleMeasure_eq_density]
  have hw : Measurable (fun x => ENNReal.ofReal (semicircleDensity x)) :=
    ENNReal.measurable_ofReal.comp continuous_semicircleDensity.measurable
  rw [semicircleDensityMeasure, integral_withDensity_eq_integral_toReal_smul hw
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (semicircleDensity_nonneg _)]
  rw [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
  rfl

end CStarAbsorption
