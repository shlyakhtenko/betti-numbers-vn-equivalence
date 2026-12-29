import CStarAbsorption.QuantileTransport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Continuous tent transport from the unit additive circle -/
namespace CStarAbsorption

open MeasureTheory

noncomputable def circleTent (z : UnitAddCircle) : ℝ := 2*‖z‖

theorem circleTent_continuous : Continuous circleTent :=
  continuous_const.mul continuous_norm

theorem circleTent_bounds (z : UnitAddCircle) : circleTent z ∈ Set.Icc (0 : ℝ) 1 := by
  have h := AddCircle.norm_le_half_period (1 : ℝ) (by norm_num) (x := z)
  norm_num at h
  unfold circleTent
  exact ⟨by positivity, by linarith⟩

theorem circleTent_preimage_Iic (r : ℝ) :
    circleTent ⁻¹' Set.Iic r = Metric.closedBall (0 : UnitAddCircle) (r/2) := by
  ext z
  simp only [Set.mem_preimage, Set.mem_Iic, Metric.mem_closedBall, dist_zero_right, circleTent]
  constructor <;> intro h <;> linarith

theorem circleTent_map_Iic (r : ℝ) :
    (volume.map circleTent) (Set.Iic r) = ENNReal.ofReal (min 1 r) := by
  rw [Measure.map_apply circleTent_continuous.measurable measurableSet_Iic,
    circleTent_preimage_Iic, AddCircle.volume_closedBall]
  congr 2
  ring

theorem uniformUnitInterval_Iic (r : ℝ) :
    uniformUnitInterval (Set.Iic r) = ENNReal.ofReal (min 1 r) := by
  rw [uniformUnitInterval, Measure.restrict_apply measurableSet_Iic]
  have he : Set.Iic r ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 (min 1 r) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, le_min_iff]
    tauto
  rw [he, Real.volume_Ioc, sub_zero]

theorem circleTent_map : (volume : Measure UnitAddCircle).map circleTent = uniformUnitInterval := by
  apply Measure.ext_of_Iic
  intro r
  rw [circleTent_map_Iic, uniformUnitInterval_Iic]

theorem circleTent_measurePreserving :
    MeasurePreserving circleTent volume uniformUnitInterval :=
  ⟨circleTent_continuous.measurable, circleTent_map⟩

noncomputable def circleSemicircle (z : UnitAddCircle) : ℝ :=
  semicircleQuantileReal (circleTent z)

theorem circleSemicircle_continuous : Continuous circleSemicircle :=
  semicircleQuantileReal_continuous.comp circleTent_continuous

theorem circleSemicircle_bounds (z : UnitAddCircle) :
    circleSemicircle z ∈ Set.Icc (-2 : ℝ) 2 := semicircleQuantileReal_bounds _

theorem circleSemicircle_measurePreserving :
    MeasurePreserving circleSemicircle volume semicircleMeasure :=
  semicircleQuantileReal_measurePreserving.comp circleTent_measurePreserving

theorem circleSemicircle_integral (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ z : UnitAddCircle, f (circleSemicircle z)) = ∫ x, f x ∂semicircleMeasure := by
  rw [← circleSemicircle_measurePreserving.map_eq, integral_map
    circleSemicircle_continuous.aemeasurable hf.aestronglyMeasurable]

theorem exists_continuous_circle_kernel (ε : ℝ) (hε : 0 < ε) :
    ∃ q : UnitAddCircle → UnitAddCircle → ℝ, Continuous (Function.uncurry q) ∧
      (∀ z w, q w z = -q z w) ∧
      (∀ z, 2*(∫ w, q z w) = circleSemicircle z) ∧
      ∀ z, Real.sqrt (∫ w, ((circleSemicircle z-circleSemicircle w)*q z w-1)^2) < ε ∧
        Real.sqrt (∫ w, ((circleSemicircle w-circleSemicircle z)*q w z-1)^2) < ε := by
  obtain ⟨q,hq,ha,hm,he⟩ := exists_continuous_corrected_kernel ε hε
  have hrow (x : ℝ) : Continuous (q x) :=
    hq.comp ((continuous_const (y := x)).prodMk continuous_id)
  have hcol (x : ℝ) : Continuous (fun y => q y x) :=
    hq.comp (continuous_id.prodMk (continuous_const (y := x)))
  refine ⟨fun z w => q (circleSemicircle z) (circleSemicircle w), ?_, ?_, ?_, ?_⟩
  · exact hq.comp ((circleSemicircle_continuous.comp continuous_fst).prodMk
      (circleSemicircle_continuous.comp continuous_snd))
  · intro z w
    exact ha _ _
  · intro z
    rw [circleSemicircle_integral _ (hrow _)]
    exact hm _
  · intro z
    have hr : Continuous (fun y => ((circleSemicircle z-y)*q (circleSemicircle z) y-1)^2) :=
      (((continuous_const.sub continuous_id).mul (hrow _)).sub continuous_const).pow 2
    have hc : Continuous (fun y => ((y-circleSemicircle z)*q y (circleSemicircle z)-1)^2) :=
      (((continuous_id.sub continuous_const).mul (hcol _)).sub continuous_const).pow 2
    rw [circleSemicircle_integral _ hr, circleSemicircle_integral _ hc]
    exact he _ (circleSemicircle_bounds z)

end CStarAbsorption
