import Microstates.EntropyFromFisher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace Microstates.RiskIntegral
open MeasureTheory Real Filter Topology Set intervalIntegral
noncomputable section
variable {V r : ℝ → ℝ} {K T h : ℝ}
    (hk : 0 ≤ K) (hb : ∀ x, r x ≤ K)
    (step : ∀ s t : ℝ, 0 ≤ s → s ≤ t → V t - V s ≤ (exp (t-s)-1)*r s)

include hk hb step

theorem bound {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hd : b-a ≤ h) :
    V b - V a ≤ (exp h-1)*K :=
  (step a b ha hab).trans (mul_le_mul_of_nonneg_left (hb a)
    (sub_nonneg.mpr (one_le_exp_iff.mpr (sub_nonneg.mpr hab))) |>.trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_right (exp_le_exp.mpr hd) _) hk))

theorem integrable {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable V volume a b := by
  have hm : AntitoneOn (fun t => V t - exp t * K) (uIcc a b) := by
    rw [uIcc_of_le hab]
    intro s hs t ht hst
    have h₁ := bound hk hb step (ha.trans hs.1) hst le_rfl
    have h₂ : exp (t-s)-1 ≤ exp t - exp s := by
      have he := mul_le_mul_of_nonneg_right (one_le_exp_iff.mpr (ha.trans hs.1))
        (sub_nonneg.mpr (one_le_exp_iff.mpr (sub_nonneg.mpr hst)))
      rw [one_mul,mul_sub,mul_one,← exp_add,add_sub_cancel] at he
      linarith
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hk]
  have hi : IntervalIntegrable (fun t => exp t * K) volume a b :=
    (by fun_prop : Continuous (fun t => exp t * K)).intervalIntegrable _ _
  simpa only [Pi.add_def,sub_add_cancel] using (hm.intervalIntegrable (μ := volume)).add hi

theorem average (hr : ∀ x, 0 ≤ r x) (hi : IntervalIntegrable r volume 0 T)
    (hh : 0 < h) (ht : h ≤ T) :
    V T - V 0 ≤ (exp h-1)/h * (∫ x in (0:ℝ)..T, r x) + 2*(exp h-1)*K := by
  have h₀ := sub_nonneg.mpr ht
  have h₁ := integrable hk hb step hh.le ht
  have h₂ := integrable hk hb step (le_refl 0) h₀
  have h₃ := integrable hk hb step (le_refl 0) hh.le
  have h₄ := integrable hk hb step h₀ (sub_le_self T hh.le)
  have hs : IntervalIntegrable (fun t => V (t+h)) volume 0 (T-h) := by
    simpa using h₁.comp_add_right h
  have hj : IntervalIntegrable r volume 0 (T-h) := hi.mono_set (by
    rw [uIcc_of_le h₀,uIcc_of_le (hh.le.trans ht)]
    exact Icc_subset_Icc le_rfl (sub_le_self _ hh.le))
  have hm := integral_mono_on h₀ (hs.sub h₂) (hj.const_mul (exp h-1))
    (fun x hx => by simpa only [add_sub_cancel_left] using step x (x+h) hx.1 (le_add_of_nonneg_right hh.le))
  rw [integral_sub hs h₂,integral_comp_add_right,zero_add,sub_add_cancel,intervalIntegral.integral_const_mul] at hm
  have hu := integral_mono_interval (μ := volume) le_rfl h₀ (sub_le_self T hh.le)
    (.of_forall hr) hi
  have hl := hm.trans (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr (one_le_exp_iff.mpr hh.le)))
  have hl₁ := integral_mono_on hh.le h₃ (intervalIntegral.intervalIntegrable_const (c := V 0 + (exp h-1)*K))
    (fun x hx => sub_le_iff_le_add'.mp (bound hk hb step le_rfl hx.1 (by simpa using hx.2)))
  have hl₂ := integral_mono_on (sub_le_self T hh.le)
    (intervalIntegral.intervalIntegrable_const (c := V T - (exp h-1)*K)) h₄
    (fun x hx => sub_le_comm.mp (bound hk hb step (h₀.trans hx.1) hx.2 (by linarith [hx.1])))
  rw [intervalIntegral.integral_const,smul_eq_mul] at hl₁ hl₂
  have he := (integral_add_adjacent_intervals h₃ h₁).trans
    (integral_add_adjacent_intervals h₂ h₄).symm
  apply le_of_mul_le_mul_left _ hh
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ hh.ne']
  linarith only [hl,hl₁,hl₂,he]

theorem total (hr : ∀ x, 0 ≤ r x) (hi : IntervalIntegrable r volume 0 T)
    (ht : 0 < T) : V T - V 0 ≤ ∫ x in (0:ℝ)..T, r x := by
  have hs : Tendsto (fun h => (exp h-1)/h) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have h := hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_exp 0)
    simpa only [zero_add,exp_zero,smul_eq_mul,div_eq_inv_mul] using
      h.mono_left (nhdsGT_le_nhdsNE 0)
  have he : Tendsto (fun h => 2*(exp h-1)*K) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (((continuous_exp.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto.sub_const
      (1:ℝ)).const_mul 2).mul_const K
  have hl := (hs.mul_const (∫ x in (0:ℝ)..T, r x)).add he
  rw [one_mul,add_zero] at hl
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with h hh hT
  exact average hk hb step hr hi hh (le_of_lt hT)

end
end Microstates.RiskIntegral
