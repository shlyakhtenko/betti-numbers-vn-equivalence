import Microstates.GaussianShift
import Microstates.GaussianAxis
import Microstates.LogKernel

namespace Microstates.GaussianCost
open GaussianAxis LogMoment MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {B : ℝ}

theorem along (hf : Test f B) (v : E) (hv : ‖v‖ = 1) (a : ℝ) :
    (∫ x, f (x + a • v) ∂stdGaussian E) ≤ log (∫ x, exp (f x) ∂stdGaussian E) + a^2/2 := by
  have hg := hf.comp (g := fun x => x + a • v) (by fun_prop)
  rw [← law v hv,integral_map (measurable v).aemeasurable hg.1.aestronglyMeasurable,
    integral_map (measurable v).aemeasurable hf.exponential.1.aestronglyMeasurable]
  refine LogKernel.compare _ _ (hf.comp (measurable v)) (hg.comp (measurable v)) ?_
  intro x
  have h := GaussianShift.cost (LogKernel.fiber (hf.comp (measurable v)) x) a
  simpa only [LogKernel.step,refresh,add_smul,add_assoc] using h

theorem translate (hf : Test f B) (v : E) :
    (∫ x, f (x + v) ∂stdGaussian E) ≤ log (∫ x, exp (f x) ∂stdGaussian E) + ‖v‖^2/2 := by
  by_cases h : v = 0
  · simp only [h,add_zero,norm_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_div]
    exact jensen hf.integrable (zero_lt_one.trans_le hf.bounds.1)
  have hn := norm_ne_zero_iff.mpr h
  simpa only [smul_inv_smul₀ hn] using along hf (‖v‖⁻¹ • v)
    (by rw [norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ hn]) ‖v‖

end
end Microstates.GaussianCost
