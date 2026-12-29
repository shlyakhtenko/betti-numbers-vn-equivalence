import Microstates.FunctionalCutoff
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

namespace Microstates.VectorMeasure
open FunctionalCutoff MeasureTheory
open scoped CompactlySupported ComplexOrder
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (T : E →L[ℂ] F) (v : E)

abbrev domain := spectrum ℝ (gram T)

def functional : C_c(domain T, ℝ) →ₚ[ℝ] ℝ where
  toFun f := value v (cfcHom (positive T).isSelfAdjoint f.toContinuousMap)
  map_add' f g := by
    change value v (cfcHom _ (f.toContinuousMap + g.toContinuousMap)) = _
    rw [map_add,map_add]
  map_smul' a f := by
    change value v (cfcHom _ (a • f.toContinuousMap)) = _
    rw [map_smul,map_smul]
    rfl
  monotone' _ _ h := FunctionalCutoff.mono v (cfcHom_mono _ h)

def law : Measure ℝ := (RealRMK.rieszMeasure (functional T v)).map Subtype.val

instance finite : IsFiniteMeasure (law T v) := by unfold law; infer_instance

theorem formula (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x, f x ∂law T v) = value v (cfc f (gram T)) := by
  let g : C_c(domain T, ℝ) := ⟨⟨fun x => f x, hf.comp continuous_subtype_val⟩,
    HasCompactSupport.of_compactSpace _⟩
  rw [law,integral_map (by fun_prop) hf.aestronglyMeasurable,
    cfc_apply f _ (positive T).isSelfAdjoint hf.continuousOn]
  exact RealRMK.integral_rieszMeasure (functional T v) g

theorem square (a : ℝ) :
    (∫ x, ramp a x ^ 2 ∂law T v) = ‖cut T a v‖^2 :=
  (formula T v _ ((FunctionalCutoff.continuous a).pow 2)).trans (mass T a v)

end
end Microstates.VectorMeasure
