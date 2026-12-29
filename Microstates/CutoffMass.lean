import Microstates.CutoffRange
import Microstates.VectorTail

namespace Microstates.CutoffMass
open FunctionalCutoff VectorMeasure CutoffRange Filter Set MeasureTheory
open scoped Topology
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (T : E →L[ℂ] F) (v : E)

theorem limit : Tendsto (fun a => ‖cut T a v‖^2) (𝓝[>] (0:ℝ))
    (𝓝 ((law T v).real (Ioi 0))) := by
  simp_rw [← VectorMeasure.square]
  have he : (∫ x, (Ioi (0:ℝ)).indicator (fun _ => (1:ℝ)) x ∂law T v) =
      (law T v).real (Ioi 0) := by
    rw [integral_indicator measurableSet_Ioi,setIntegral_const,smul_eq_mul,mul_one]
  rw [← he]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
  · exact Eventually.of_forall fun a => (VectorTail.integrable T v a).aestronglyMeasurable
  · refine Eventually.of_forall fun a => Eventually.of_forall fun t => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (unit a t).1 (unit a t).2
  · exact integrable_const _
  refine Eventually.of_forall fun t => tendsto_const_nhds.congr' ?_
  by_cases ht : 0 < t
  · have hs : Tendsto (fun a : ℝ => a^2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).pow 2)
    filter_upwards [eventually_mem_nhdsWithin,hs.eventually (gt_mem_nhds ht)] with a ha h
    rw [indicator_of_mem (mem_Ioi.mpr ht),ramp,max_eq_left ht.le,
      min_eq_left ((one_le_div (sq_pos_of_pos (show 0 < a from ha))).mpr h.le),one_pow]
  exact Eventually.of_forall fun a => by
    simp [indicator_of_notMem (show t ∉ Ioi 0 from ht),ramp,max_eq_right (le_of_not_gt ht)]

theorem estimate (w : E) :
    ‖T.kerᗮ.starProjection v‖ ≤ Real.sqrt ((law T v).real (Ioi 0)) +
      2 * ‖T.kerᗮ.starProjection v - gram T w‖ := by
  let x := T.kerᗮ.starProjection v
  have hl : Tendsto (fun a : ℝ => a^2 * ‖w‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).pow 2).mul_const ‖w‖)
  apply sub_nonpos.mp
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hl
  filter_upwards [eventually_mem_nhdsWithin] with a ha
  change 0 < a at ha
  have h : ‖cut T a x‖ ≤ Real.sqrt ((law T v).real (Ioi 0)) := by
    rw [show x = T.kerᗮ.starProjection v from rfl,kernel T ha]
    exact Real.le_sqrt_of_sq_le (VectorTail.upper T v a)
  have hc := contraction T a (x - gram T w)
  rw [map_sub] at hc
  have h1 := norm_sub_norm_le x (gram T w)
  have h2 := norm_sub_norm_le (gram T w) (cut T a (gram T w))
  have h3 := norm_sub_norm_le (cut T a (gram T w)) (cut T a x)
  rw [norm_sub_rev] at h3
  linarith only [h,hc,h1,h2,h3,defect T ha w]

theorem identity : (law T v).real (Ioi 0) = ‖T.kerᗮ.starProjection v‖^2 := by
  apply le_antisymm
  · apply le_of_tendsto (limit T v)
    filter_upwards [eventually_mem_nhdsWithin] with a ha
    exact pow_le_pow_left₀ (norm_nonneg _) (by
      rw [← kernel T ha v]
      exact contraction _ _ _) _
  have h : T.kerᗮ.starProjection v ∈ (gram T).range.topologicalClosure := by
    rw [CutoffRange.range]
    exact T.kerᗮ.starProjection_apply_mem v
  have b : ((gram T).range.topologicalClosure : Set E) ⊆
      {y | ‖T.kerᗮ.starProjection v‖ ≤ Real.sqrt ((law T v).real (Ioi 0)) +
        2 * ‖T.kerᗮ.starProjection v - y‖} := by
    apply closure_minimal _ (isClosed_le continuous_const (by fun_prop))
    rintro _ ⟨w,rfl⟩
    exact estimate T v w
  have e : ‖T.kerᗮ.starProjection v‖ ≤ Real.sqrt ((law T v).real (Ioi 0)) := by
    simpa only [mem_setOf_eq,sub_self,norm_zero,mul_zero,add_zero] using b h
  exact (pow_le_pow_left₀ (norm_nonneg _) e 2).trans_eq (Real.sq_sqrt measureReal_nonneg)

end
end Microstates.CutoffMass
