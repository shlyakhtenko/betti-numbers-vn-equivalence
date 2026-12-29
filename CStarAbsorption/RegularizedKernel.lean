import CStarAbsorption.SemicircleDensity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Prod

/-! # The regularized antisymmetric scalar kernel and its correction -/
namespace CStarAbsorption

noncomputable def regularizedKernel (t x y : ℝ) : ℝ := (x-y)/((x-y)^2+t^2)

theorem regularizedKernel_denominator_pos (t x y : ℝ) (ht : 0 < t) :
    0 < (x-y)^2+t^2 := by nlinarith [sq_nonneg (x-y), sq_pos_of_pos ht]

theorem regularizedKernel_antisymmetric (t x y : ℝ) :
    regularizedKernel t y x = -regularizedKernel t x y := by
  unfold regularizedKernel
  rw [show y-x = -(x-y) by ring, neg_sq, neg_div]

theorem regularizedKernel_continuous (t : ℝ) (ht : 0 < t) :
    Continuous (fun z : ℝ × ℝ => regularizedKernel t z.1 z.2) := by
  apply Continuous.div (continuous_fst.sub continuous_snd)
    (((continuous_fst.sub continuous_snd).pow 2).add continuous_const)
  intro z
  exact ne_of_gt (regularizedKernel_denominator_pos t z.1 z.2 ht)

theorem regularizedKernel_residual (t x y : ℝ) (ht : 0 < t) :
    (x-y)*regularizedKernel t x y - 1 = -t^2/((x-y)^2+t^2) := by
  unfold regularizedKernel
  field_simp [ne_of_gt (regularizedKernel_denominator_pos t x y ht)]
  ring

noncomputable def correctedKernel (t : ℝ) (h : ℝ → ℝ) (x y : ℝ) : ℝ :=
  regularizedKernel t x y + (h x-h y)/2

theorem correctedKernel_antisymmetric (t : ℝ) (h : ℝ → ℝ) (x y : ℝ) :
    correctedKernel t h y x = -correctedKernel t h x y := by
  rw [correctedKernel, correctedKernel, regularizedKernel_antisymmetric]
  ring

theorem correctedKernel_continuous (t : ℝ) (ht : 0 < t) (h : ℝ → ℝ) (hh : Continuous h) :
    Continuous (fun z : ℝ × ℝ => correctedKernel t h z.1 z.2) :=
  (regularizedKernel_continuous t ht).add
    (((hh.comp continuous_fst).sub (hh.comp continuous_snd)).div_const 2)

theorem correctedKernel_residual (t : ℝ) (h : ℝ → ℝ) (x y : ℝ) (ht : 0 < t) :
    (x-y)*correctedKernel t h x y - 1 =
      -t^2/((x-y)^2+t^2) + (x-y)*(h x-h y)/2 := by
  have he := regularizedKernel_residual t x y ht
  unfold correctedKernel
  linarith

theorem regularizedKernel_abs_le (t x y : ℝ) (ht : 0 < t) :
    |regularizedKernel t x y| ≤ (2*t)⁻¹ := by
  rw [regularizedKernel, abs_div, abs_of_pos (regularizedKernel_denominator_pos t x y ht)]
  apply (div_le_iff₀ (regularizedKernel_denominator_pos t x y ht)).mpr
  rw [← div_eq_inv_mul]
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2*t)).mpr
  have he : (x-y)^2 = |x-y|^2 := (sq_abs _).symm
  have hs := sq_nonneg (|x-y|-t)
  rw [he]
  nlinarith

open MeasureTheory in
theorem antisymmetric_double_integral_zero {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (q : X → X → ℝ)
    (hq : Integrable (Function.uncurry q) (μ.prod μ))
    (hanti : ∀ x y, q y x = -q x y) : (∫ x, ∫ y, q x y ∂μ ∂μ) = 0 := by
  have hs := integral_integral_swap hq
  have he : (∫ x, ∫ y, q x y ∂μ ∂μ) = -(∫ x, ∫ y, q x y ∂μ ∂μ) := by
    calc
      _ = ∫ y, ∫ x, q x y ∂μ ∂μ := hs
      _ = ∫ y, ∫ x, -q y x ∂μ ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun y => integral_congr_ae
          (Filter.Eventually.of_forall (fun x => hanti y x)))
      _ = _ := by simp_rw [integral_neg]
  linarith

open MeasureTheory in
theorem correctedKernel_marginal (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (t : ℝ) (h : ℝ → ℝ) (x : ℝ)
    (hq : Integrable (regularizedKernel t x) μ) (hh : Integrable h μ)
    (hcenter : (∫ y, h y ∂μ) = 0)
    (hdef : h x = x - 2*(∫ y, regularizedKernel t x y ∂μ)) :
    2*(∫ y, correctedKernel t h x y ∂μ) = x := by
  have hi : Integrable (fun y => (h x-h y)/2) μ :=
    ((integrable_const (h x)).sub hh).div_const 2
  simp only [correctedKernel]
  rw [integral_add hq hi, integral_div, integral_sub (integrable_const (h x)) hh,
    integral_const, probReal_univ, one_smul, hcenter]
  linarith

theorem regularized_discriminant_bound (t x : ℝ) (ht : 0 < t)
    (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    (Real.sqrt ((4+t^2-x^2)^2+4*x^2*t^2) - (4+t^2-x^2))/2 ≤ 2*t := by
  have hx2 : x^2 ≤ 4 := by nlinarith [hx.1,hx.2]
  have hA : 0 ≤ 4+t^2-x^2 := by nlinarith [sq_nonneg t]
  have hsq : (4+t^2-x^2)^2+4*x^2*t^2 ≤ (4+t^2-x^2+4*t)^2 := by
    have hprod := mul_nonneg (sub_nonneg.mpr hx2) (show 0 ≤ t^2+2*t by positivity)
    nlinarith [sq_nonneg t]
  have hs := Real.sqrt_le_iff.mpr
    ⟨(show 0 ≤ 4+t^2-x^2+4*t by positivity), hsq⟩
  linarith

open MeasureTheory in
theorem regularizedKernel_integrable_prod (μ ν : Measure ℝ) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (t : ℝ) (ht : 0 < t) :
    Integrable (Function.uncurry (regularizedKernel t)) (μ.prod ν) := by
  apply Integrable.of_bound (regularizedKernel_continuous t ht).aestronglyMeasurable ((2*t)⁻¹)
  exact Filter.Eventually.of_forall (fun z => by
    simpa only [Function.uncurry_apply_pair, Real.norm_eq_abs] using regularizedKernel_abs_le t z.1 z.2 ht)

open MeasureTheory in
theorem regularizedKernel_integrable_row (μ : Measure ℝ) [IsFiniteMeasure μ]
    (t x : ℝ) (ht : 0 < t) : Integrable (regularizedKernel t x) μ := by
  have hc : Continuous (regularizedKernel t x) :=
    (regularizedKernel_continuous t ht).comp (continuous_const.prodMk continuous_id)
  apply Integrable.of_bound hc.aestronglyMeasurable ((2*t)⁻¹)
  exact Filter.Eventually.of_forall (fun y => by
    simpa only [Real.norm_eq_abs] using regularizedKernel_abs_le t x y ht)

open MeasureTheory in
theorem regularizedKernel_double_integral_zero (μ : Measure ℝ) [IsFiniteMeasure μ]
    (t : ℝ) (ht : 0 < t) : (∫ x, ∫ y, regularizedKernel t x y ∂μ ∂μ) = 0 :=
  antisymmetric_double_integral_zero μ (regularizedKernel t)
    (regularizedKernel_integrable_prod μ μ t ht) (regularizedKernel_antisymmetric t)

open MeasureTheory in
noncomputable def kernelMarginalDefect (μ : Measure ℝ) (t x : ℝ) : ℝ :=
  x - 2*(∫ y, regularizedKernel t x y ∂μ)

open MeasureTheory in
theorem kernelMarginalDefect_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (t : ℝ) (ht : 0 < t) (hx : Integrable (fun x : ℝ => x) μ) :
    Integrable (kernelMarginalDefect μ t) μ :=
  hx.sub ((regularizedKernel_integrable_prod μ μ t ht).integral_prod_left.const_mul 2)

open MeasureTheory in
theorem kernelMarginalDefect_centered (μ : Measure ℝ) [IsFiniteMeasure μ]
    (t : ℝ) (ht : 0 < t) (hx : Integrable (fun x : ℝ => x) μ)
    (hm : (∫ x : ℝ, x ∂μ) = 0) : (∫ x, kernelMarginalDefect μ t x ∂μ) = 0 := by
  change (∫ x, (x - 2*(∫ y, regularizedKernel t x y ∂μ)) ∂μ) = 0
  rw [integral_sub (f := fun x : ℝ => x)
    (g := fun x => 2*(∫ y, regularizedKernel t x y ∂μ)) hx
    ((regularizedKernel_integrable_prod μ μ t ht).integral_prod_left.const_mul 2),
    integral_const_mul, regularizedKernel_double_integral_zero μ t ht, hm]
  ring

open MeasureTheory in
theorem correctedKernel_exact_marginal (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (t : ℝ) (ht : 0 < t) (hx : Integrable (fun x : ℝ => x) μ)
    (hm : (∫ x : ℝ, x ∂μ) = 0) (x : ℝ) :
    2*(∫ y, correctedKernel t (kernelMarginalDefect μ t) x y ∂μ) = x :=
  correctedKernel_marginal μ t _ x (regularizedKernel_integrable_row μ t x ht)
    (kernelMarginalDefect_integrable μ t ht hx) (kernelMarginalDefect_centered μ t ht hx hm) rfl

end CStarAbsorption
