import CStarAbsorption.QuantileTransport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! The inverse semicircle quantile coordinate and its probability law. -/
namespace CStarAbsorption
open MeasureTheory

noncomputable def semicircleUniformCoordinate (x : ℝ) : ℝ :=
  semicircleAngularCDF (Real.arccos (x / 2))

theorem semicircleUniformCoordinate_continuous : Continuous semicircleUniformCoordinate :=
  semicircleAngularCDF_continuous.comp (Real.continuous_arccos.comp
    (continuous_id.div_const 2))

theorem semicircleUniformCoordinate_bounds (x : ℝ) :
    semicircleUniformCoordinate x ∈ Set.Icc (0 : ℝ) 1 :=
  semicircleAngularCDF_mem_unitInterval _ ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

theorem semicircleQuantile_uniformCoordinate (x : ℝ) (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    semicircleQuantileReal (semicircleUniformCoordinate x) = x := by
  rw [semicircleUniformCoordinate, semicircleQuantileReal_cdf _
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩]
  rw [Real.cos_arccos (by linarith [hx.1]) (by linarith [hx.2])]
  ring

theorem semicircleUniformCoordinate_quantile (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    semicircleUniformCoordinate (semicircleQuantileReal u) = u := by
  rw [semicircleQuantileReal, Set.projIcc_of_mem _ hu]
  change semicircleAngularCDF (Real.arccos
    (2 * Real.cos (semicircleAngularCDFOrderIso.symm ⟨u, hu⟩) / 2)) = u
  have he (x : ℝ) : 2 * x / 2 = x := by ring
  rw [he, Real.arccos_cos (semicircleAngularCDFOrderIso.symm ⟨u, hu⟩).property.1
    (semicircleAngularCDFOrderIso.symm ⟨u, hu⟩).property.2]
  exact semicircleAngularCDF_inverse ⟨u, hu⟩

theorem semicircleUniformCoordinate_map :
    semicircleMeasure.map semicircleUniformCoordinate = uniformUnitInterval := by
  rw [← semicircleQuantileReal_map,
    Measure.map_map semicircleUniformCoordinate_continuous.measurable
      semicircleQuantileReal_continuous.measurable]
  have h : semicircleUniformCoordinate ∘ semicircleQuantileReal =ᵐ[uniformUnitInterval] id := by
    change ∀ᵐ u ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
      semicircleUniformCoordinate (semicircleQuantileReal u) = u
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact semicircleUniformCoordinate_quantile u ⟨hu.1.le, hu.2⟩
  rw [Measure.map_congr h, Measure.map_id]

theorem semicircleUniformCoordinate_measurePreserving :
    MeasurePreserving semicircleUniformCoordinate semicircleMeasure uniformUnitInterval :=
  ⟨semicircleUniformCoordinate_continuous.measurable, semicircleUniformCoordinate_map⟩

noncomputable def semicircleUniformHomeomorph :
    Set.Icc (-2 : ℝ) 2 ≃ₜ Set.Icc (0 : ℝ) 1 where
  toFun x := ⟨semicircleUniformCoordinate x, semicircleUniformCoordinate_bounds x⟩
  invFun u := ⟨semicircleQuantileReal u, semicircleQuantileReal_bounds u⟩
  left_inv x := Subtype.ext (semicircleQuantile_uniformCoordinate x x.property)
  right_inv u := Subtype.ext (semicircleUniformCoordinate_quantile u u.property)
  continuous_toFun := (semicircleUniformCoordinate_continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (semicircleQuantileReal_continuous.comp continuous_subtype_val).subtype_mk _

end CStarAbsorption
