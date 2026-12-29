import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Sharp quarter-turn estimate for an approximate rotation -/
namespace CStarAbsorption
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem rotation_combination_hasDerivAt (x y e : ℝ → B) (t : ℝ)
    (hx : HasDerivAt x (y t + e t) t) (hy : HasDerivAt y (-x t) t) :
    HasDerivAt (fun u => Real.sin u • x u + Real.cos u • y u) (Real.sin t • e t) t := by
  have h := ((Real.hasDerivAt_sin t).smul hx).add ((Real.hasDerivAt_cos t).smul hy)
  convert h using 1
  simp only [smul_add, smul_neg, neg_smul]
  abel

theorem quarterTurn_norm_estimate [CompleteSpace B] (x y e : ℝ → B)
    (he : Continuous e) (K : ℝ) (hK : ∀ t, ‖e t‖ ≤ K)
    (hx : ∀ t, HasDerivAt x (y t + e t) t)
    (hy : ∀ t, HasDerivAt y (-x t) t) :
    ‖x (Real.pi / 2) - y 0‖ ≤ K := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := Real.pi / 2)
    (fun t _ => rotation_combination_hasDerivAt x y e t (hx t) (hy t))
    ((Real.continuous_sin.smul he).intervalIntegrable 0 (Real.pi / 2))
  simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_zero, Real.cos_zero,
    one_smul, zero_smul, add_zero, zero_add] at hi
  rw [← hi]
  have hb := intervalIntegral.norm_integral_le_of_norm_le
    (μ := MeasureTheory.volume) (f := fun t => Real.sin t • e t)
    (g := fun t => Real.sin t * K)
    (show (0 : ℝ) ≤ Real.pi / 2 by positivity) (Filter.Eventually.of_forall ?_)
    ((Real.continuous_sin.mul continuous_const).intervalIntegrable 0 (Real.pi / 2))
  · simpa only [intervalIntegral.integral_mul_const, integral_sin,
      Real.cos_zero, Real.cos_pi_div_two, sub_zero, one_mul] using hb
  · intro t ht
    have hs : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le
      (ht.2.trans (by linarith [Real.pi_pos]))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left (hK t) hs

end CStarAbsorption
