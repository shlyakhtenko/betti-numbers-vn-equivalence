import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Microstates.LogTail
open MeasureTheory Set Real Filter
open scoped Topology
noncomputable section

def depth (t : ℝ) := max (-4 * log (max t 0)) 0

theorem measurable : Measurable depth := by
  unfold depth
  fun_prop

theorem nonneg (t : ℝ) : 0 ≤ depth t := le_max_right _ _

theorem cutoff {u t : ℝ} (hu : 0 < u) :
    u ∈ Ioc 0 (depth t) ↔ t ∈ Ioc 0 (exp (-u / 4)) := by
  by_cases ht : 0 < t
  · rw [mem_Ioc,mem_Ioc,and_iff_right hu,and_iff_right ht,depth,max_eq_left ht.le,
      le_max_iff,or_iff_left (not_le.mpr hu),← Real.log_le_iff_le_exp ht]
    constructor <;> intro h <;> linarith
  · simp [depth,max_eq_right (le_of_not_gt ht),ht]

def slice (u t : ℝ) := (Ioc 0 (depth t)).indicator (fun _ => (1 : ℝ)) u

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

def mass (u : ℝ) := μ.real (Ioc 0 (exp (-u / 4)))

omit [IsFiniteMeasure μ] in
theorem horizontal {u : ℝ} (hu : 0 < u) : (∫ t, slice u t ∂μ) = mass μ u := by
  have e : slice u = (Ioc 0 (exp (-u / 4))).indicator (fun _ => (1 : ℝ)) := by
    funext t
    simp only [slice,indicator,cutoff hu]
  rw [e,integral_indicator measurableSet_Ioc,setIntegral_const,smul_eq_mul,mul_one,mass]

theorem vertical {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    (∫ u in Ioc 0 T, slice u t) = min T (depth t) := by
  change (∫ u in Ioc 0 T, (Ioc 0 (depth t)).indicator (fun _ => (1 : ℝ)) u) = _
  rw [setIntegral_indicator measurableSet_Ioc,Ioc_inter_Ioc,setIntegral_const,
    smul_eq_mul,mul_one,Real.volume_real_Ioc,max_self,sub_zero,
    max_eq_left (le_min hT (nonneg t))]

theorem joint (T : ℝ) :
    Integrable (Function.uncurry slice) ((volume.restrict (Ioc 0 T)).prod μ) := by
  letI : IsFiniteMeasure (volume.restrict (Ioc 0 T)) := by infer_instance
  have e : Function.uncurry slice =
      {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ depth p.2}.indicator (fun _ => (1 : ℝ)) := by
    ext p
    simp [Function.uncurry,slice,indicator]
  rw [e]
  exact (integrable_const _).indicator
    ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst (measurable.comp measurable_snd)))

theorem fubini {T : ℝ} (hT : 0 ≤ T) :
    (∫ u in Ioc 0 T, mass μ u) = ∫ t, min T (depth t) ∂μ := by
  rw [← show (∫ u in Ioc 0 T, ∫ t, slice u t ∂μ) = ∫ u in Ioc 0 T, mass μ u from
    integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun _ hu => horizontal μ hu.1),
    integral_integral_swap (joint μ T)]
  exact integral_congr_ae (Eventually.of_forall (vertical hT))

theorem integrable (T : ℝ) : IntegrableOn (mass μ) (Ioc 0 T) := by
  exact (joint μ T).integral_prod_left.congr
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hu => horizontal μ hu.1)

theorem sublinear :
    Tendsto (fun T => (∫ u in Ioc 0 T, mass μ u) / T) atTop (𝓝 0) := by
  have h : Tendsto (fun T : ℝ => ∫ t, min T (depth t) / T ∂μ) atTop
      (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    · exact Eventually.of_forall fun T =>
        ((measurable_const.min measurable).div_const T).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with T hT
      refine Eventually.of_forall fun t => ?_
      rw [Real.norm_of_nonneg (div_nonneg (le_min hT.le (nonneg t)) hT.le)]
      exact (div_le_one hT).mpr (min_le_left _ _)
    · exact integrable_const _
    · refine Eventually.of_forall fun t => ?_
      apply (tendsto_const_nhds.div_atTop (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
        (a := depth t)).congr'
      filter_upwards [eventually_ge_atTop (depth t)] with T hT
      simp [min_eq_right hT]
  rw [integral_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  rw [integral_div,fubini μ hT]

theorem bounded (hlog : Integrable (fun t : ℝ => log (max t 0)) μ)
    {T : ℝ} (hT : 0 ≤ T) :
    (∫ u in Ioc 0 T, mass μ u) ≤ 4 * ∫ t : ℝ, |log (max t 0)| ∂μ := by
  rw [fubini μ hT,← integral_const_mul]
  have hm : Integrable (fun t => min T (depth t)) μ :=
    (joint μ T).integral_prod_right.congr (Eventually.of_forall (vertical hT))
  apply integral_mono hm (hlog.abs.const_mul 4)
  intro t
  apply (min_le_right _ _).trans
  unfold depth
  exact max_le (by linarith [neg_le_abs (log (max t 0))]) (by positivity)

end
end Microstates.LogTail
