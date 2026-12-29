import Microstates.FisherCut

namespace Microstates.FisherBound
open MeasureTheory Set Real Filter LogTail FisherCut
open scoped Topology
noncomputable section

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {K r : ℝ} {J : ℝ → ℝ}

omit [IsFiniteMeasure μ] in
theorem score {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    (Q : E →L[ℂ] D) (P : E →L[ℂ] E) (hp : ∀ v, ‖P v‖ ≤ ‖v‖) {u : ℝ}
    (hcut : ∀ v, level u * ‖P v‖ ≤ ‖Q v‖) (z S : E)
    (he : ‖Q (z - S)‖ ≤ K * level u ^ 2)
    (hr : r ≤ ‖P S‖^2 + mass μ u) (hz : ‖z‖^2 ≤ J u) :
    r ≤ J u + mass μ u + 2 * ‖S‖ * K * level u := by
  linarith only [hr,hz,FisherCut.projection Q P hp hcut z S he]

variable (hk : 0 ≤ K) (hi : ∀ T, IntegrableOn J (Ioc 0 T))
    (hj : ∀ u > 0, r ≤ J u + mass μ u + K * level u)
include hk hi hj

theorem integrated {T : ℝ} (ht : 0 ≤ T) :
    r * T ≤ (∫ u in Ioc 0 T, J u) + (∫ u in Ioc 0 T, mass μ u) + 4*K := by
  have h := integral_mono_ae (μ := volume.restrict (Ioc 0 T)) (integrable_const r)
    (((hi T).add (LogTail.integrable μ T)).add ((FisherCut.integrable T).const_mul K))
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hu => hj _ hu.1)
  simp only [Pi.add_apply] at h
  have hm : Integrable (fun x => J x + mass μ x) (volume.restrict (Ioc 0 T)) :=
    (hi T).add (LogTail.integrable μ T)
  rw [integral_add hm
    ((FisherCut.integrable T).const_mul K),integral_add (hi T) (LogTail.integrable μ T),
    integral_const_mul,FisherCut.integral ht,setIntegral_const,smul_eq_mul,
    Real.volume_real_Ioc,sub_zero,max_eq_left ht] at h
  linarith [mul_nonneg hk (FisherCut.pos T).le]

theorem uniform (hlog : Integrable (fun t : ℝ => log (max t 0)) μ)
    {T : ℝ} (ht : 0 ≤ T) :
    r*T ≤ (∫ u in Ioc 0 T, J u) + 4 * (∫ t : ℝ, |log (max t 0)| ∂μ) + 4*K := by
  linarith only [integrated hk hi hj ht, LogTail.bounded μ hlog ht]

theorem leading {d : ℝ} (hd : d < r) :
    ∀ᶠ T in atTop, d*T ≤ (∫ u in Ioc 0 T, J u) + 4*K := by
  filter_upwards [eventually_gt_atTop 0, (sublinear μ).eventually
    (gt_mem_nhds (sub_pos.mpr hd))] with T ht he
  have h := (div_lt_iff₀ ht).mp he
  linarith only [h,integrated hk hi hj ht.le]

end
end Microstates.FisherBound
