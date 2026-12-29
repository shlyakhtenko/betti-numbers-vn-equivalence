import CStarAbsorption.AngularDistribution
import Mathlib.Topology.Order.ProjIcc

/-! # Uniform-interval transport to the semicircle measure -/
namespace CStarAbsorption

open MeasureTheory

noncomputable def semicircleQuantileReal (u : ℝ) : ℝ :=
  semicircleQuantile (Set.projIcc 0 1 (by norm_num) u)

theorem semicircleQuantileReal_continuous : Continuous semicircleQuantileReal :=
  semicircleQuantile_continuous.comp continuous_projIcc

theorem semicircleQuantileReal_cdf (θ : ℝ) (hθ : θ ∈ Set.Icc 0 Real.pi) :
    semicircleQuantileReal (semicircleAngularCDF θ) = 2*Real.cos θ := by
  unfold semicircleQuantileReal
  rw [Set.projIcc_of_mem _ (semicircleAngularCDF_mem_unitInterval θ hθ)]
  exact semicircleQuantile_cdf ⟨θ,hθ⟩

theorem semicircleQuantileReal_integral (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ u in (0 : ℝ)..1, f (semicircleQuantileReal u)) =
      ∫ x, f x ∂semicircleMeasure := by
  have h := intervalIntegral.integral_comp_mul_deriv
    (a := 0) (b := Real.pi) (g := fun u => f (semicircleQuantileReal u))
    (fun θ _ => semicircleAngularCDF_hasDerivAt θ)
    continuous_semicircleAngleWeight.continuousOn
    (hf.comp semicircleQuantileReal_continuous)
  rw [semicircleAngularCDF_zero, semicircleAngularCDF_pi] at h
  rw [← h, integral_semicircleMeasure_real f hf]
  apply intervalIntegral.integral_congr
  intro θ hθ
  have ht : θ ∈ Set.Icc 0 Real.pi := by
    simpa only [Set.uIcc_of_le Real.pi_pos.le] using hθ
  simp only [Function.comp_apply, semicircleQuantileReal_cdf θ ht]
  exact mul_comm _ _

noncomputable def uniformUnitInterval : Measure ℝ := volume.restrict (Set.Ioc 0 1)

theorem uniformUnitInterval_probability : IsProbabilityMeasure uniformUnitInterval where
  measure_univ := by simp [uniformUnitInterval]

attribute [instance] uniformUnitInterval_probability

theorem semicircleQuantileReal_map :
    uniformUnitInterval.map semicircleQuantileReal = semicircleMeasure := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map semicircleQuantileReal_continuous.aemeasurable
    f.continuous.aestronglyMeasurable]
  change (∫ u in Set.Ioc (0 : ℝ) 1, f (semicircleQuantileReal u)) = _
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact semicircleQuantileReal_integral f f.continuous

theorem semicircleQuantileReal_bounds (u : ℝ) :
    semicircleQuantileReal u ∈ Set.Icc (-2 : ℝ) 2 :=
  semicircleQuantile_bounds _

theorem semicircleQuantileReal_measurePreserving :
    MeasurePreserving semicircleQuantileReal uniformUnitInterval semicircleMeasure :=
  ⟨semicircleQuantileReal_continuous.measurable, semicircleQuantileReal_map⟩

theorem semicircleQuantileReal_integral_measure (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ u, f (semicircleQuantileReal u) ∂uniformUnitInterval) =
      ∫ x, f x ∂semicircleMeasure := by
  rw [← semicircleQuantileReal_map, integral_map
    semicircleQuantileReal_continuous.aemeasurable hf.aestronglyMeasurable]

end CStarAbsorption
