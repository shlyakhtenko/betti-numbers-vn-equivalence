import CStarAbsorption.AmbientDerivationSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Continuity in the time parameter from radial summability -/
namespace CStarAbsorption
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]

theorem exponentialSeries_continuousOn (u : ℕ → B) (R : ℝ)
    (h : Summable (fun n => R ^ n / (n.factorial : ℝ) * ‖u n‖)) :
    ContinuousOn (fun z : ℂ => ∑' n : ℕ, (z ^ n / (n.factorial : ℂ)) • u n)
      {z : ℂ | ‖z‖ ≤ R} := by
  refine continuousOn_tsum (u := fun n => R ^ n / (n.factorial : ℝ) * ‖u n‖) ?_ h ?_
  · intro n
    exact (by fun_prop : Continuous (fun z : ℂ => (z ^ n / (n.factorial : ℂ)) • u n)).continuousOn
  · intro n z hz
    simp only [norm_smul, norm_div, norm_pow, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz n) (by positivity))
      (norm_nonneg _)

theorem exponentialSeries_continuousAt (u : ℕ → B) (R : ℝ)
    (h : Summable (fun n => R ^ n / (n.factorial : ℝ) * ‖u n‖))
    (z : ℂ) (hz : ‖z‖ < R) :
    ContinuousAt (fun w : ℂ => ∑' n : ℕ, (w ^ n / (n.factorial : ℂ)) • u n) z := by
  apply (exponentialSeries_continuousOn u R h).continuousAt
  have ho : IsOpen {w : ℂ | ‖w‖ < R} := isOpen_lt continuous_norm continuous_const
  have hsub : {w : ℂ | ‖w‖ < R} ⊆ {w : ℂ | ‖w‖ ≤ R} := by
    intro w hw
    change ‖w‖ ≤ R
    exact (show ‖w‖ < R from hw).le
  exact Filter.mem_of_superset (ho.mem_nhds hz) hsub

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]

theorem ambientDerivationSeries_continuousAt (D : A →ₗ[ℂ] A) (ι : A →ₗᵢ[ℂ] B)
    (a : A) (r : ℝ)
    (hsum : ∀ w : ℂ, ‖w‖ < r → Summable
      (fun n => ‖(w ^ n / (n.factorial : ℂ)) • (D : A → A)^[n] a‖))
    (z : ℂ) (hz : ‖z‖ < r) : ContinuousAt (fun w => ambientDerivationSeries D ι w a) z := by
  obtain ⟨R, hzR, hRr⟩ := exists_between hz
  have hR : 0 ≤ R := le_trans (norm_nonneg z) hzR.le
  apply exponentialSeries_continuousAt (fun n => ι ((D ^ n) a)) R _ z hzR
  have hRc : ‖(R : ℂ)‖ < r := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR] using hRr
  have h := hsum (R : ℂ) hRc
  simpa only [norm_smul, norm_div, norm_pow, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR,
    LinearIsometry.norm_map, Module.End.pow_apply] using h

end CStarAbsorption
