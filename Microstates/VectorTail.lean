import Microstates.VectorMeasure
import Microstates.LogTail

namespace Microstates.VectorTail
open MeasureTheory Set FunctionalCutoff VectorMeasure
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (T : E →L[ℂ] F) (v : E)

theorem integrable (a : ℝ) : Integrable (fun t => ramp a t ^ 2) (law T v) := by
  apply (integrable_const 1).mono' ((FunctionalCutoff.continuous a).pow 2).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun t => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (unit a t).1 (unit a t).2

theorem upper (a : ℝ) : ‖cut T a v‖^2 ≤ (law T v).real (Ioi 0) := by
  rw [← VectorMeasure.square,← show (∫ x, (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) x
    ∂law T v) = (law T v).real (Ioi 0) from by rw [integral_indicator measurableSet_Ioi,setIntegral_const,smul_eq_mul,mul_one]]
  apply integral_mono (integrable T v a) ((integrable_const _).indicator measurableSet_Ioi)
  intro t
  by_cases h : 0 < t
  · rw [indicator_of_mem (mem_Ioi.mpr h)]
    exact pow_le_one₀ (unit a t).1 (unit a t).2
  simp [indicator_of_notMem (show t ∉ Ioi 0 from h),ramp,max_eq_right (le_of_not_gt h)]

theorem lower {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    (law T v).real (Ioi 0) ≤ ‖cut T a v‖^2 + (law T v).real (Ioc 0 a) := by
  have h : (law T v).real (Ioi a) ≤ ‖cut T a v‖^2 := by
    rw [← VectorMeasure.square,← show (∫ x, (Ioi a).indicator (fun _ => (1 : ℝ)) x
      ∂law T v) = (law T v).real (Ioi a) from by rw [integral_indicator measurableSet_Ioi,setIntegral_const,smul_eq_mul,mul_one]]
    apply integral_mono ((integrable_const _).indicator measurableSet_Ioi) (integrable T v a)
    intro t
    by_cases h : a < t
    · have ht : a^2 ≤ t := (pow_le_of_le_one ha.le ha' (by decide : (2:ℕ) ≠ 0)).trans h.le
      change (Ioi a).indicator (fun _ => (1:ℝ)) t ≤ ramp a t ^ 2
      rw [indicator_of_mem (mem_Ioi.mpr h),ramp,max_eq_left (ha.trans h).le,
        min_eq_left ((one_le_div (sq_pos_of_pos ha)).mpr ht),one_pow]
    rw [indicator_of_notMem (show t ∉ Ioi a from h)]
    exact sq_nonneg _
  rw [← Ioc_union_Ioi_eq_Ioi ha.le,measureReal_union Ioc_disjoint_Ioi_same measurableSet_Ioi,add_comm]
  exact add_le_add_left h _

end
end Microstates.VectorTail
