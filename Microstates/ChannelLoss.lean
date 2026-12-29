import Microstates.ChannelClip

namespace Microstates.ChannelLoss
open MeasureTheory Real ChannelRisk ChannelClip
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ : Measure E}
    [IsProbabilityMeasure μ] {p K r : ℝ} {P : E → E}

theorem expectation (hp : 0 < p) (hP : Measurable P) (hr : 0 ≤ r)
    {x : E} (hx : ‖√p • x‖ + √r ≤ K) :
    Integrable (loss p (clip p K P) x) μ ∧
      (∫ z, loss p (clip p K P) x z ∂μ) ≤ r + μ.real {z | ¬ loss p P x z ≤ r} * (2*K)^2 := by
  have hm := ChannelClip.measurable hP p K
  have hx' : ‖√p • x‖ ≤ K := le_trans (le_add_of_nonneg_right (sqrt_nonneg _)) hx
  have hb := bounded hp ((norm_nonneg _).trans hx') P hx'
  have hi : Integrable (loss p (clip p K P) x) μ := by
    apply Integrable.of_bound (Measurable.aestronglyMeasurable (by unfold loss; fun_prop)) ((2*K)^2)
    filter_upwards with z
    rw [Real.norm_of_nonneg (show 0 ≤ loss p (clip p K P) x z from sq_nonneg _)]
    exact hb z
  refine ⟨hi,?_⟩
  let D := {z | ¬ loss p P x z ≤ r}
  have hd : MeasurableSet D := (measurableSet_le (show Measurable (loss p P x) by
    unfold loss; fun_prop) measurable_const).compl
  have hj := (integrable_const (μ := μ) ((2*K)^2)).indicator hd
  have he : (loss p (clip p K P) x) ≤
      (fun _ => r) + D.indicator (fun _ => (2*K)^2) := by
    intro z
    rw [Pi.add_apply]
    by_cases h : loss p P x z ≤ r
    · rw [Set.indicator_of_notMem (show z ∉ D from not_not.mpr h),add_zero]
      exact good hp hx h
    · rw [Set.indicator_of_mem (show z ∈ D from h)]
      exact (hb z).trans (le_add_of_nonneg_left hr)
  have h := integral_mono hi ((integrable_const r).add hj) he
  rw [integral_add' (integrable_const r) hj,integral_const,probReal_univ,one_smul,
    integral_indicator hd,setIntegral_const,smul_eq_mul] at h
  exact h

end
end Microstates.ChannelLoss
