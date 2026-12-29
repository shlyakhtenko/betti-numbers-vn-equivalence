import Microstates.LogMoment

namespace Microstates.GaussianShift
open Real MeasureTheory ProbabilityTheory LogMoment
noncomputable section
local notation "γ" => gaussianReal 0 1

theorem tilt (f : ℝ → ℝ) (a : ℝ) :
    (∫ x, exp (f (x+a) - a*x - a^2/2) ∂γ) = ∫ x, exp (f x) ∂γ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_add_right_eq_self (fun x => gaussianPDFReal 0 1 x • exp (f x)) a]
  apply integral_congr_ae
  filter_upwards with x
  simp only [gaussianPDFReal,NNReal.coe_one,sub_zero,smul_eq_mul,mul_assoc,← exp_add]
  ring_nf

theorem cost {f : ℝ → ℝ} {B : ℝ} (hf : Test f B) (a : ℝ) :
    (∫ x, f (x+a) ∂γ) ≤ log (∫ x, exp (f x) ∂γ) + a^2/2 := by
  have h₁ : Integrable (fun x => f (x+a)) γ :=
    (hf.comp (g := fun x => x+a) (by fun_prop)).integrable
  have h₂ : Integrable (fun x => a*x) γ := IsGaussian.integrable_fun_id.const_mul _
  have h₃ : Integrable (fun x => f (x+a) - a*x) γ := h₁.sub h₂
  have hi : Integrable (fun x => f (x+a) - a*x - a^2/2) γ := h₃.sub (integrable_const _)
  have h := jensen hi (by rw [tilt]; exact lt_of_lt_of_le zero_lt_one (hf.bounds.1))
  rw [tilt,integral_sub h₃ (integrable_const _),integral_sub h₁ h₂,
    integral_const_mul,integral_id_gaussianReal] at h
  simpa using sub_le_iff_le_add.mp h

end
end Microstates.GaussianShift
