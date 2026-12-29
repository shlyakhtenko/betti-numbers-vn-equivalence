import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace Microstates.ArgCut
open Complex Filter
open scoped Real ComplexConjugate Topology
noncomputable section

def weight (δ : ℝ) (z : ℂ) := min 1 (‖1 + z‖ / δ)
def log (δ : ℝ) (z : ℂ) : ℂ := ((weight δ z * z.arg : ℝ) : ℂ) * I

variable {δ : ℝ} {z : ℂ}

theorem nonneg (hδ : 0 < δ) (z : ℂ) : 0 ≤ weight δ z :=
  le_min zero_le_one (div_nonneg (norm_nonneg _) hδ.le)

theorem bound (hδ : 0 < δ) (z : ℂ) : ‖log δ z‖ ≤ weight δ z * π := by
  rw [log,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (nonneg hδ z)]
  exact mul_le_mul_of_nonneg_left (abs_arg_le_pi z) (nonneg hδ z)

theorem uniform (hδ : 0 < δ) (z : ℂ) : ‖log δ z‖ ≤ π :=
  (bound hδ z).trans (mul_le_of_le_one_left Real.pi_pos.le (min_le_left _ _))

theorem away (hz : ‖z‖ = 1) (hne : z ≠ -1) : z ∈ slitPlane := by
  refine mem_slitPlane_iff_arg.mpr ⟨fun h => hne ?_,norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)⟩
  have e := norm_mul_exp_arg_mul_I z
  rw [hz,ofReal_one,one_mul,h,exp_pi_mul_I] at e
  exact e.symm

@[simp] theorem at_neg (δ : ℝ) : log δ (-1) = 0 := by simp [log,weight]

theorem continuous (hδ : 0 < δ) (hz : ‖z‖ = 1) : ContinuousAt (log δ) z := by
  have hw : Continuous (weight δ) := by unfold weight; fun_prop
  by_cases h : z = -1
  · subst z
    rw [ContinuousAt,at_neg]
    apply squeeze_zero_norm (bound hδ)
    have ht := ((hw.mul continuous_const : Continuous (fun w => weight δ w * π))).tendsto (-1)
    simpa [weight] using ht
  · unfold log
    exact ((hw.continuousAt.mul (continuousAt_arg (away hz h))).ofReal).mul continuousAt_const

theorem skew (δ : ℝ) (z : ℂ) : conj (log δ z) = -log δ z := by simp [log]

theorem odd (δ : ℝ) (hz : ‖z‖ = 1) : log δ (conj z) = -log δ z := by
  by_cases h : z = -1
  · simp [h]
  have e : weight δ (conj z) = weight δ z := by
    unfold weight
    rw [show 1 + conj z = conj (1 + z) by simp,norm_conj]
  rw [log,log,e,arg_conj,if_neg (slitPlane_arg_ne_pi (away hz h))]
  simp

theorem exact_of_le (hδ : 0 < δ) (h : δ ≤ ‖1 + z‖) :
    log δ z = (z.arg : ℂ) * I := by
  have h1 : 1 ≤ ‖1 + z‖ / δ := (le_div_iff₀ hδ).mpr (by simpa using h)
  simp [log,weight,min_eq_left h1]

theorem exp_error (hδ : 0 < δ) (hz : ‖z‖ = 1) :
    ‖(exp (log δ z) - z) * (1 + z)‖ ≤ 2 * δ := by
  by_cases h : δ ≤ ‖1 + z‖
  · have e := norm_mul_exp_arg_mul_I z
    rw [hz,ofReal_one,one_mul] at e
    rw [exact_of_le hδ h,e,sub_self,zero_mul,norm_zero]
    positivity
  rw [norm_mul]
  apply mul_le_mul _ (le_of_not_ge h) (norm_nonneg _) (by norm_num)
  exact (norm_sub_le _ _).trans (by rw [log,norm_exp_ofReal_mul_I,hz]; norm_num)

theorem diff_error {η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (z : ℂ) :
    ‖(log δ z - log η z) * (1 + z)‖ ≤ (2 * π) * max δ η := by
  by_cases h : max δ η ≤ ‖1 + z‖
  · rw [exact_of_le hδ ((le_max_left _ _).trans h),
      exact_of_le hη ((le_max_right _ _).trans h),sub_self,zero_mul,norm_zero]
    positivity
  rw [norm_mul]
  refine mul_le_mul ?_ (le_of_not_ge h) (norm_nonneg _) (by positivity)
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (uniform hδ z) (uniform hη z))

end
end Microstates.ArgCut
