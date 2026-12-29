import Microstates.GUENorm
import Microstates.ChannelTest

namespace Microstates.ChannelSuccess
open MeasureTheory ProbabilityTheory Filter Topology MatrixTuple GUE PackingReduction HighProbability
open scoped GaussianPacking Matrix.Norms.L2Operator
noncomputable section

def success (m N : ℕ) (r : ℝ) :=
  (stdGaussian (Space m N)).real {z | ‖(N:ℝ)⁻¹ • z‖ < r}

theorem limit (m : ℕ) {r : ℝ} (hr : Real.sqrt m * 16 < r) :
    Tendsto (fun N => success m N r) atTop (𝓝 1) := by
  have h₁ := HighProbability.finite (μ := law) (Set.finite_univ (α := Fin m))
    (fun j N ω => ‖(sampleMatrix N ω j.val).val‖ ≤ 16)
    (fun j _ => GUENorm.cutoff le_rfl j.val)
  have h : holds law (fun N ω => ‖first sampleMatrix m N ω‖ < r) := by
    apply HighProbability.mono h₁
    filter_upwards with N ω hω
    have hb := MatrixTuple.cutoff (x := first sampleMatrix m N ω)
      (show (0:ℝ) ≤ 16 by norm_num) (fun j => hω j (Set.mem_univ j))
    rw [Metric.mem_closedBall,dist_zero_right] at hb
    exact hb.trans_lt hr
  unfold holds at h
  have he (N : ℕ) : success m N r =
      1 - (law N).real {ω | ¬ ‖first sampleMatrix m N ω‖ < r} := by
    have hm : MeasurableSet {z : Space m N | ¬ ‖z‖ < r} :=
      (measurableSet_lt measurable_norm measurable_const).compl
    rw [(law_first m N).measureReal_eq (p := fun z => ¬ ‖z‖ < r) hm,
      SmallBall.scaledGaussian,map_measureReal_apply (by fun_prop) hm]
    unfold success
    rw [show (fun x : Space m N => (N:ℝ)⁻¹ • x) ⁻¹' {z | ¬ ‖z‖ < r} =
      {z | ‖(N:ℝ)⁻¹ • z‖ < r}ᶜ from rfl,measureReal_compl (by measurability),probReal_univ]
    ring
  simp_rw [he]
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h

end
end Microstates.ChannelSuccess
