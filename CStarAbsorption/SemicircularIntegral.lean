import CStarAbsorption.SemicircularMoments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Trigonometric evaluation of the semicircular polynomial basis -/

namespace CStarAbsorption

open Polynomial

theorem semicircularPolynomial_eq_chebyshev (n : ℕ) :
    semicircularPolynomial n = Polynomial.Chebyshev.S ℂ (n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [semicircularPolynomial]
  | one => simp [semicircularPolynomial]
  | more n ih₀ ih₁ =>
    rw [semicircularPolynomial, ih₀, ih₁]
    simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, Polynomial.Chebyshev.S_add_two]

theorem semicircularPolynomial_eval_cos (n : ℕ) (z : ℂ) :
    (semicircularPolynomial n).eval (2 * Complex.cos z) * Complex.sin z =
      Complex.sin (((n : ℂ) + 1) * z) := by
  rw [semicircularPolynomial_eq_chebyshev]
  have h := congrArg (fun p : Polynomial ℂ => p.eval (Complex.cos z))
    (Polynomial.Chebyshev.S_comp_two_mul_X ℂ (n : ℤ))
  simp only [eval_comp, eval_mul, eval_ofNat, eval_X] at h
  rw [h, Polynomial.Chebyshev.U_complex_cos]
  simp only [Int.cast_natCast]

theorem integral_complex_cos_nat_mul (n : ℕ) (hn : n ≠ 0) :
    (∫ θ in (0 : ℝ)..Real.pi, Complex.cos ((n : ℂ) * θ)) = 0 := by
  rw [integral_cos_mul_complex (by exact_mod_cast hn)]
  simp only [Complex.ofReal_zero, mul_zero, Complex.sin_zero, zero_div, sub_zero]
  have h : Complex.sin ((n : ℂ) * (Real.pi : ℂ)) = 0 := by
    exact_mod_cast Real.sin_nat_mul_pi n
  rw [h, zero_div]

theorem integral_complex_sine_pair (n : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi,
      Complex.sin (((n : ℂ) + 1) * θ) * Complex.sin θ) =
      if n = 0 then (Real.pi : ℂ) / 2 else 0 := by
  have heq : ∀ θ : ℝ,
      Complex.sin (((n : ℂ) + 1) * θ) * Complex.sin θ =
        (Complex.cos ((n : ℂ) * θ) - Complex.cos (((n : ℂ) + 2) * θ)) / 2 := by
    intro θ
    have h₁ : (n : ℂ) * θ = ((n : ℂ) + 1) * θ - θ := by ring
    have h₂ : ((n : ℂ) + 2) * θ = ((n : ℂ) + 1) * θ + θ := by ring
    rw [h₁, h₂, Complex.cos_sub, Complex.cos_add]
    ring
  simp_rw [heq]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h₂ : (∫ θ in (0 : ℝ)..Real.pi, Complex.cos (((n : ℂ) + 2) * θ)) = 0 := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      integral_complex_cos_nat_mul (n + 2) (by omega)
  rw [h₂, sub_zero]
  by_cases hn : n = 0
  · subst n
    simp
  · rw [integral_complex_cos_nat_mul n hn, if_neg hn, zero_div]

theorem continuous_angularPolynomialIntegrand (p : Polynomial ℂ) :
    Continuous (fun θ : ℝ => p.eval (2 * Complex.cos θ) * (Complex.sin θ) ^ 2) := by
  fun_prop

noncomputable def angularPolynomialFunctional : Polynomial ℂ →ₗ[ℂ] ℂ where
  toFun p := (2 / (Real.pi : ℂ)) *
    ∫ θ in (0 : ℝ)..Real.pi, p.eval (2 * Complex.cos θ) * (Complex.sin θ) ^ 2
  map_add' p q := by
    simp only [eval_add, add_mul]
    rw [intervalIntegral.integral_add
      ((continuous_angularPolynomialIntegrand p).intervalIntegrable _ _)
      ((continuous_angularPolynomialIntegrand q).intervalIntegrable _ _), mul_add]
  map_smul' c p := by
    simp only [eval_smul, smul_eq_mul, RingHom.id_apply, mul_assoc]
    rw [intervalIntegral.integral_const_mul]
    ring

theorem angularPolynomialFunctional_basis (n : ℕ) :
    angularPolynomialFunctional (semicircularPolynomial n) = if n = 0 then 1 else 0 := by
  change (2 / (Real.pi : ℂ)) *
    (∫ θ in (0 : ℝ)..Real.pi,
      (semicircularPolynomial n).eval (2 * Complex.cos θ) * (Complex.sin θ) ^ 2) = _
  have heq : ∀ θ : ℝ,
      (semicircularPolynomial n).eval (2 * Complex.cos θ) * (Complex.sin θ) ^ 2 =
        Complex.sin (((n : ℂ) + 1) * θ) * Complex.sin θ := by
    intro θ
    rw [pow_two, ← mul_assoc, semicircularPolynomial_eval_cos]
  simp_rw [heq]
  rw [integral_complex_sine_pair]
  split_ifs
  · have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  · exact mul_zero _

theorem angularPolynomialFunctional_eq_coord (p : Polynomial ℂ) :
    angularPolynomialFunctional p = semicircularPolynomialBasis.repr p 0 := by
  have h : angularPolynomialFunctional = semicircularPolynomialBasis.coord 0 := by
    apply semicircularPolynomialBasis.ext
    intro n
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    rw [semicircularPolynomialBasis_apply]
    exact angularPolynomialFunctional_basis n
  exact DFunLike.congr_fun h p

/-- The actual vacuum law agrees with the semicircle angular integral on every polynomial. -/
theorem polynomial_vacuum_angular_integral {G : Type*} [One G] (p : Polynomial ℂ) :
    vacuumFunctional (Polynomial.aeval (semicircularOperator G) p) =
      (2 / (Real.pi : ℂ)) *
        ∫ θ in (0 : ℝ)..Real.pi, p.eval (2 * Complex.cos θ) * (Complex.sin θ) ^ 2 := by
  rw [polynomial_vacuum_expectation, ← angularPolynomialFunctional_eq_coord]
  rfl

open MeasureTheory

noncomputable def semicircleAngleWeight (θ : ℝ) : ℝ :=
  (2 / Real.pi) * (Real.sin θ) ^ 2

theorem semicircleAngleWeight_nonneg (θ : ℝ) : 0 ≤ semicircleAngleWeight θ := by
  unfold semicircleAngleWeight
  positivity

theorem continuous_semicircleAngleWeight : Continuous semicircleAngleWeight := by
  unfold semicircleAngleWeight
  fun_prop

theorem integral_semicircleAngleWeight :
    (∫ θ in (0 : ℝ)..Real.pi, semicircleAngleWeight θ) = 1 := by
  unfold semicircleAngleWeight
  rw [intervalIntegral.integral_const_mul, integral_sin_sq]
  simp only [Real.sin_zero, Real.cos_zero, zero_mul, Real.sin_pi, Real.cos_pi,
    sub_zero, zero_add]
  field_simp

theorem integrable_semicircleAngleWeight :
    Integrable semicircleAngleWeight (volume.restrict (Set.Ioc 0 Real.pi)) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp
    (continuous_semicircleAngleWeight.intervalIntegrable _ _)

/-- The normalized sin² density on the angular interval. -/
noncomputable def semicircleAngleMeasure : Measure ℝ :=
  (volume.restrict (Set.Ioc 0 Real.pi)).withDensity
    (fun θ => ENNReal.ofReal (semicircleAngleWeight θ))

theorem semicircleAngleMeasure_probability : IsProbabilityMeasure semicircleAngleMeasure where
  measure_univ := by
    simp only [semicircleAngleMeasure, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_semicircleAngleWeight
      (Filter.Eventually.of_forall semicircleAngleWeight_nonneg)]
    rw [← intervalIntegral.integral_of_le Real.pi_pos.le, integral_semicircleAngleWeight]
    exact ENNReal.ofReal_one

attribute [instance] semicircleAngleMeasure_probability

/-- The semicircle probability measure in angular coordinates, x = 2 cos θ. -/
noncomputable def semicircleMeasure : Measure ℝ :=
  semicircleAngleMeasure.map (fun θ : ℝ => 2 * Real.cos θ)

theorem semicircleMeasure_probability : IsProbabilityMeasure semicircleMeasure :=
  Measure.isProbabilityMeasure_map (by fun_prop)

attribute [instance] semicircleMeasure_probability

theorem integral_semicircleMeasure (f : ℝ → ℂ) (hf : Continuous f) :
    (∫ x, f x ∂semicircleMeasure) =
      ∫ θ in (0 : ℝ)..Real.pi, semicircleAngleWeight θ • f (2 * Real.cos θ) := by
  have hw : Measurable (fun θ => ENNReal.ofReal (semicircleAngleWeight θ)) :=
    ENNReal.measurable_ofReal.comp continuous_semicircleAngleWeight.measurable
  rw [semicircleMeasure, integral_map (by fun_prop) hf.aestronglyMeasurable,
    semicircleAngleMeasure, integral_withDensity_eq_integral_toReal_smul
      hw
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (semicircleAngleWeight_nonneg _)]
  exact (intervalIntegral.integral_of_le Real.pi_pos.le).symm

/-- Polynomial moments of the concrete operator agree with a defined probability measure. -/
theorem polynomial_vacuum_semicircleMeasure {G : Type*} [One G] (p : Polynomial ℂ) :
    vacuumFunctional (Polynomial.aeval (semicircularOperator G) p) =
      ∫ x : ℝ, p.eval (x : ℂ) ∂semicircleMeasure := by
  rw [polynomial_vacuum_angular_integral, integral_semicircleMeasure _ (by fun_prop)]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  simp only [semicircleAngleWeight, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_pow,
    Complex.ofReal_sin, Complex.ofReal_cos]
  ring

theorem semicircleMeasure_ae_bounds :
    ∀ᵐ x ∂semicircleMeasure, x ∈ Set.Icc (-2 : ℝ) 2 := by
  change ∀ᵐ x ∂semicircleAngleMeasure.map (fun θ : ℝ => 2 * Real.cos θ),
    (-2 : ℝ) ≤ x ∧ x ≤ 2
  rw [ae_map_iff (by fun_prop) measurableSet_Icc]
  apply Filter.Eventually.of_forall
  intro θ
  constructor
  · nlinarith [Real.neg_one_le_cos θ]
  · nlinarith [Real.cos_le_one θ]

end CStarAbsorption
