import CStarAbsorption.ResolventCutoff
import CStarAbsorption.SemicircularCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Decay of semicircle polynomial cutoff integrals -/
namespace CStarAbsorption
open MeasureTheory Filter

theorem semicircleMeasure_ae_ne_zero : ∀ᵐ x ∂semicircleMeasure, x ≠ 0 := by
  rw [semicircleMeasure_eq_density]
  unfold semicircleDensityMeasure
  exact Measure.ae_ne _ 0

theorem cutoff_square_bounds (N : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    0 ≤ (resolventCutoff N (x^2))^2 ∧ (resolventCutoff N (x^2))^2 ≤ 1 := by
  have hx2 : x^2 ≤ 4 := by nlinarith [hx.1, hx.2]
  have hbase : 0 ≤ 1-x^2/4 := by linarith
  have hle : 1-x^2/4 ≤ 1 := by nlinarith [sq_nonneg x]
  constructor
  · positivity
  · exact pow_le_one₀ (pow_nonneg hbase N) (pow_le_one₀ hbase hle) 

theorem cutoff_square_tendsto_zero (x : ℝ) (hx : x ∈ Set.Icc (-2 : ℝ) 2)
    (hne : x ≠ 0) :
    Tendsto (fun N : ℕ => (resolventCutoff N (x^2))^2) atTop (nhds 0) := by
  have hx2 : x^2 ≤ 4 := by nlinarith [hx.1, hx.2]
  have hbase : 0 ≤ 1-x^2/4 := by linarith
  have hlt : 1-x^2/4 < 1 := by nlinarith [sq_pos_of_ne_zero hne]
  simpa only [resolventCutoff, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hbase hlt).pow 2

theorem semicircle_cutoff_integrals_tendsto_zero :
    Tendsto (fun N : ℕ => ∫ x, (resolventCutoff N (x^2))^2 ∂semicircleMeasure)
      atTop (nhds 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := semicircleMeasure)
    (F := fun N x => (resolventCutoff N (x^2))^2) (f := fun _ => (0 : ℝ))
    (fun _ => (1 : ℝ))
    (fun N => (((resolventCutoff_continuous N).comp (continuous_id.pow 2)).pow 2).aestronglyMeasurable)
    (integrable_const 1) (fun N => ?_) ?_
  · simpa only [integral_zero] using h
  · filter_upwards [semicircleMeasure_ae_bounds] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (cutoff_square_bounds N x hx).2
  · filter_upwards [semicircleMeasure_ae_bounds, semicircleMeasure_ae_ne_zero] with x hx hne
    exact cutoff_square_tendsto_zero x hx hne

theorem polynomial_functional_limit_of_moments
    {A B : Type*} [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B]
    (φ : A →ₗ[ℝ] ℂ) (ψ : B →ₗ[ℝ] ℂ) (a : ℕ → A) (b : B)
    (hm : ∀ k : ℕ, Tendsto (fun n => φ ((a n)^k)) atTop (nhds (ψ (b^k))))
    (p : Polynomial ℝ) :
    Tendsto (fun n => φ (Polynomial.aeval (a n) p)) atTop
      (nhds (ψ (Polynomial.aeval b p))) := by
  simp_rw [Polynomial.aeval_eq_sum_range, map_sum, map_smul]
  exact tendsto_finsetSum _ (fun k _ => (hm k).const_smul (p.coeff k))

noncomputable def resolventCutoffPolynomial (N : ℕ) : Polynomial ℝ :=
  (1 - Polynomial.C (1/4) * Polynomial.X)^N

theorem resolventCutoffPolynomial_eval (N : ℕ) (s : ℝ) :
    (resolventCutoffPolynomial N).eval s = resolventCutoff N s := by
  simp only [resolventCutoffPolynomial, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    resolventCutoff]
  congr 2
  ring

theorem cfc_cutoff_square_eq_aeval {B : Type*} [CStarAlgebra B]
    (a : B) (ha : IsSelfAdjoint a) (N : ℕ) :
    (cfc (resolventCutoff N) a)^2 = Polynomial.aeval a ((resolventCutoffPolynomial N)^2) := by
  rw [map_pow, ← cfc_polynomial _ _ ha]
  congr 2
  funext s
  exact (resolventCutoffPolynomial_eval N s).symm

open Complementation in
theorem real_polynomial_square_vacuum_integral {G : Type*} [One G] (p : Polynomial ℝ) :
    vacuumFunctional (Polynomial.aeval ((semicircularOperator G)^2) p) =
      ((∫ x, p.eval (x^2) ∂semicircleMeasure) : ℝ) := by
  have h := real_polynomial_vacuum_angular (G := G) (p.comp (Polynomial.X^2))
  simpa only [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, Polynomial.eval_comp,
    Polynomial.eval_pow, Polynomial.eval_X,
    ← integral_semicircleMeasure_real (fun x => p.eval (x^2)) (by fun_prop)] using h

open Complementation in
theorem cutoff_functional_limit_of_catalan_moments
    {A : Type*} [CStarAlgebra A] (φ : A →ₗ[ℝ] ℂ) (a : ℕ → A)
    (ha : ∀ n, IsSelfAdjoint (a n))
    (hm : ∀ k : ℕ, Tendsto (fun n => φ ((a n)^k)) atTop (nhds (catalan k : ℂ)))
    (N : ℕ) :
    Tendsto (fun n => φ ((cfc (resolventCutoff N) (a n))^2)) atTop
      (nhds (((∫ x, (resolventCutoff N (x^2))^2 ∂semicircleMeasure) : ℝ) : ℂ)) := by
  let ψ := ((vacuumFunctionalCLM Unit).toLinearMap).restrictScalars ℝ
  have hm' : ∀ k : ℕ, Tendsto (fun n => φ ((a n)^k)) atTop
      (nhds (ψ (((semicircularOperator Unit)^2)^k))) := by
    intro k
    have he : ψ (((semicircularOperator Unit)^2)^k) = (catalan k : ℂ) := by
      change vacuumFunctional (((semicircularOperator Unit)^2)^k) = _
      rw [← pow_mul]
      exact semicircularMoment_even Unit k
    rw [he]
    exact hm k
  have h := polynomial_functional_limit_of_moments φ ψ a
    ((semicircularOperator Unit)^2) hm' ((resolventCutoffPolynomial N)^2)
  have he : ψ (Polynomial.aeval ((semicircularOperator Unit)^2)
      ((resolventCutoffPolynomial N)^2)) =
      (((∫ x, (resolventCutoff N (x^2))^2 ∂semicircleMeasure) : ℝ) : ℂ) := by
    change vacuumFunctional _ = _
    rw [real_polynomial_square_vacuum_integral]
    simp only [Polynomial.eval_pow, resolventCutoffPolynomial_eval]
  rw [he] at h
  apply h.congr'
  exact Eventually.of_forall (fun n => congrArg φ (cfc_cutoff_square_eq_aeval (a n) (ha n) N).symm)

open scoped ComplexOrder in
theorem resolvent_positiveFunctional_majorant
    {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (φ : B →ₚ[ℂ] ℂ) (hφ : φ 1 = 1)
    (a : B) (ha : 0 ≤ a) (N : ℕ) (ε t : ℝ) (hε : 0 < ε) (ht : 0 ≤ t)
    (hcut : ∀ x ∈ Set.Icc 0 ε, (1 : ℝ)/2 ≤ (resolventCutoff N x)^2) :
    (φ (Ring.inverse (1+t • a))).re ≤
      2*(φ ((cfc (resolventCutoff N) a)^2)).re + (1+t*ε)⁻¹ := by
  have h := (Complex.le_def.mp (φ.monotone
    (resolvent_inverse_majorant a ha N ε t hε ht hcut))).1
  change _ ≤ (φ.toLinearMap
    ((2 : ℝ) • (cfc (resolventCutoff N) a)^2 + algebraMap ℝ B ((1+t*ε)⁻¹))).re at h
  rw [map_add, Algebra.algebraMap_eq_smul_one,
    φ.toLinearMap.map_smul_of_tower,
    φ.toLinearMap.map_smul_of_tower] at h
  have hn : φ.toLinearMap 1 = 1 := hφ
  simpa only [hn, Complex.add_re,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im, mul_one, mul_zero, zero_mul, sub_zero] using h

open scoped ComplexOrder in
theorem resolvent_trace_tendsto_zero_of_catalan_moments
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) (hφ : φ 1 = 1) (a : ℕ → A) (ha : ∀ n, 0 ≤ a n)
    (t : ℕ → ℝ) (ht : ∀ n, 0 ≤ t n) (htop : Tendsto t atTop atTop)
    (hm : ∀ k : ℕ, Tendsto (fun n => φ ((a n)^k)) atTop
      (nhds (catalan k : ℂ))) :
    Tendsto (fun n => (φ (Ring.inverse (1+t n • a n))).re)
      atTop (nhds 0) := by
  apply cutoff_two_parameter_limit _
    (fun N n => (φ ((cfc (resolventCutoff N) (a n))^2)).re)
    (fun N => ∫ x, (resolventCutoff N (x^2))^2 ∂semicircleMeasure)
  · intro n
    exact (Complex.nonneg_iff.mp (φ.map_nonneg
      (resolvent_inverse_nonneg (a n) (ha n) (t n) (ht n)))).1
  · intro N
    have h := cutoff_functional_limit_of_catalan_moments
      (φ.toLinearMap.restrictScalars ℝ) a
      (fun n => IsSelfAdjoint.of_nonneg (ha n)) hm N
    exact Complex.continuous_re.continuousAt.tendsto.comp h
  · exact semicircle_cutoff_integrals_tendsto_zero
  · intro N
    obtain ⟨ε, hε, _, hcut⟩ := resolventCutoff_near_zero N
    refine ⟨fun n => (1+t n*ε)⁻¹, ?_, ?_⟩
    · exact (tendsto_atTop_add_const_left atTop 1 (htop.atTop_mul_const hε)).inv_tendsto_atTop
    · intro n
      exact resolvent_positiveFunctional_majorant φ hφ (a n) (ha n) N ε (t n) hε (ht n) hcut

end CStarAbsorption
