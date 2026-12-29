import Microstates.FunctionalCutoff

namespace Microstates.CutoffRange
open FunctionalCutoff ContinuousLinearMap
open scoped ComplexOrder InnerProductSpace
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (T : E →L[ℂ] F)

theorem scalar {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    ‖t - ramp a t * t‖ ≤ a^2 := by
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (mul_le_of_le_one_left ht (unit a t).2))]
  by_cases h : t ≤ a^2
  · exact (sub_le_self _ (mul_nonneg (unit a t).1 ht)).trans h
  rw [ramp,max_eq_left ht,min_eq_left ((one_le_div (sq_pos_of_pos ha)).mpr (le_of_not_ge h)),
    one_mul,sub_self]
  exact sq_nonneg _

theorem defect {a : ℝ} (ha : 0 < a) (y : E) :
    ‖gram T y - cut T a (gram T y)‖ ≤ a^2 * ‖y‖ := by
  have hs := (positive T).isSelfAdjoint
  have hc := (FunctionalCutoff.continuous a).continuousOn (s := spectrum ℝ (gram T))
  have h : ‖cfc (fun t => id t - ramp a t * id t) (gram T)‖ ≤ a^2 :=
    norm_cfc_le (sq_nonneg _) (fun _ hx => scalar ha (spectrum_nonneg_of_nonneg (positive T) hx))
  rw [cfc_sub id (fun t => ramp a t * id t) _ continuousOn_id (hc.mul continuousOn_id),
    cfc_mul _ id _ hc continuousOn_id,cfc_id ℝ _ hs] at h
  exact ((gram T - cut T a * gram T).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))

theorem range : (gram T).range.topologicalClosure = T.kerᗮ := by
  have he : (gram T).ker = T.ker := by
    ext x
    change gram T x = 0 ↔ T x = 0
    constructor
    · intro h
      have eq := FunctionalCutoff.square T x
      rw [value_apply,h,inner_zero_right,Complex.zero_re] at eq
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp eq.symm)
    intro h
    rw [gram,comp_apply,h,map_zero]
  rw [← Submodule.orthogonal_orthogonal_eq_closure,
    (positive T).isSelfAdjoint.isStarNormal.orthogonal_range,he]

theorem kernel {a : ℝ} (ha : 0 < a) (x : E) :
    cut T a (T.kerᗮ.starProjection x) = cut T a x := by
  have h := bound T ha (T.ker.starProjection x)
  rw [show T (T.ker.starProjection x) = 0 from T.ker.starProjection_apply_mem x,norm_zero] at h
  have he := norm_eq_zero.mp (le_antisymm
    (nonpos_of_mul_nonpos_right h ha) (norm_nonneg _))
  rw [Submodule.starProjection_orthogonal_val,map_sub,he,sub_zero]

end
end Microstates.CutoffRange
