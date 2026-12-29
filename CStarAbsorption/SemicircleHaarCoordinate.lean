import CStarAbsorption.SemicircleUniformCoordinate
import CStarAbsorption.HaarCharacterMoments
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The inverse semicircle quantile, followed by the quotient to the circle. -/
namespace CStarAbsorption
open MeasureTheory

noncomputable def semicircleHaarCoordinate (x : ℝ) : UnitAddCircle :=
  (semicircleUniformCoordinate x : UnitAddCircle)

theorem semicircleHaarCoordinate_continuous : Continuous semicircleHaarCoordinate :=
  (AddCircle.continuous_mk' (1 : ℝ)).comp semicircleUniformCoordinate_continuous

theorem semicircleHaarCoordinate_measurePreserving :
    MeasurePreserving semicircleHaarCoordinate semicircleMeasure volume := by
  have h : MeasurePreserving ((↑) : ℝ → UnitAddCircle) uniformUnitInterval volume := by
    simpa [uniformUnitInterval] using UnitAddCircle.measurePreserving_mk 0
  exact h.comp semicircleUniformCoordinate_measurePreserving

theorem semicircleHaarCoordinate_integral (f : UnitAddCircle → ℂ) (hf : Continuous f) :
    (∫ x, f (semicircleHaarCoordinate x) ∂semicircleMeasure) =
      ∫ z : UnitAddCircle, f z := by
  rw [← semicircleHaarCoordinate_measurePreserving.map_eq,
    integral_map semicircleHaarCoordinate_continuous.aemeasurable hf.aestronglyMeasurable]

theorem semicircleHaarCoordinate_fourier_integral (n : ℤ) :
    (∫ x, fourier n (semicircleHaarCoordinate x) ∂semicircleMeasure) =
      if n = 0 then 1 else 0 := by
  rw [semicircleHaarCoordinate_integral _ (fourier n).continuous,
    unitCircle_fourier_integral]

theorem semicircleHaarCoordinate_fourier_gram (m n : ℤ) :
    (∫ x, star (fourier m (semicircleHaarCoordinate x)) *
      fourier n (semicircleHaarCoordinate x) ∂semicircleMeasure) =
      if m = n then 1 else 0 := by
  calc
    _ = ∫ z : UnitAddCircle, star (fourier m z) * fourier n z :=
      semicircleHaarCoordinate_integral (fun z => star (fourier m z) * fourier n z)
        ((fourier m).continuous.star.mul (fourier n).continuous)
    _ = _ := unitCircle_fourier_gram m n

end CStarAbsorption
