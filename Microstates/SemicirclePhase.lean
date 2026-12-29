import CStarAbsorption.CircleTent
import CStarAbsorption.HaarCharacterMoments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! A generating semicircle coordinate. The half-open interval fixes the seam. -/
namespace Microstates.SemicirclePhase
open CStarAbsorption MeasureTheory
noncomputable section

def sample (z : UnitAddCircle) : ℝ :=
  semicircleQuantileReal (AddCircle.equivIoc 1 0 z).val

def phase (x : ℝ) : UnitAddCircle :=
  (semicircleAngularCDF (Real.arccos (x/2)) : ℝ)

theorem continuous_phase : Continuous phase := by
  exact (AddCircle.continuous_mk' (1 : ℝ)).comp
    (semicircleAngularCDF_continuous.comp (Real.continuous_arccos.comp (by fun_prop)))

theorem uniform :
    MeasurePreserving (fun z : UnitAddCircle => (AddCircle.equivIoc 1 0 z).val)
      volume uniformUnitInterval := by
  have h := (measurePreserving_subtype_coe (measurableSet_Ioc (a := (0 : ℝ)) (b := 0+1))
    (μa := volume)).comp (AddCircle.measurePreserving_equivIoc 1 (a := 0))
  simpa only [zero_add, uniformUnitInterval, Function.comp_def] using h

theorem distribution : MeasurePreserving sample volume semicircleMeasure :=
  semicircleQuantileReal_measurePreserving.comp uniform

theorem inverse (z : UnitAddCircle) : phase (sample z) = z := by
  let a := AddCircle.equivIoc 1 0 z
  have ha : a.val ∈ Set.Icc (0 : ℝ) 1 := ⟨a.property.1.le, by simpa using a.property.2⟩
  let t : Set.Icc (0 : ℝ) 1 := ⟨a.val, ha⟩
  let θ := semicircleAngularCDFOrderIso.symm t
  have hq : sample z = 2 * Real.cos θ := by
    change semicircleQuantile (Set.projIcc 0 1 _ a.val) = _
    rw [Set.projIcc_of_mem _ ha]
    rfl
  rw [hq, phase, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    Real.arccos_cos θ.property.1 θ.property.2, semicircleAngularCDF_inverse]
  exact (AddCircle.equivIoc 1 0).symm_apply_apply z

theorem haar : MeasurePreserving phase semicircleMeasure volume := by
  refine ⟨continuous_phase.measurable, ?_⟩
  rw [← distribution.map_eq, Measure.map_map continuous_phase.measurable distribution.measurable]
  simp [Function.comp_def, inverse]

theorem recover : ∀ᵐ x ∂semicircleMeasure, sample (phase x) = x := by
  rw [← distribution.map_eq, ae_map_iff distribution.measurable.aemeasurable]
  · simp [inverse]
  · exact measurableSet_eq_fun (distribution.measurable.comp continuous_phase.measurable)
      measurable_id

theorem character (n : ℤ) :
    (∫ x : ℝ, fourier n (phase x) ∂semicircleMeasure) = if n = 0 then 1 else 0 := by
  have h := unitCircle_fourier_integral n
  rw [← haar.map_eq, integral_map haar.measurable.aemeasurable
    (fourier n).continuous.aestronglyMeasurable] at h
  exact h

end
end Microstates.SemicirclePhase
