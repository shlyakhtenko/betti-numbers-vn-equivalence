import CStarAbsorption.SeriesRemainder
import Mathlib.Analysis.Complex.RealDeriv

/-! # Differentiation at zero by a quadratic remainder -/
namespace CStarAbsorption
open scoped Topology
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]

omit [CompleteSpace B] in
theorem exponentialSeries_at_zero (u : ℕ → B) :
    (∑' n : ℕ, ((0 : ℂ) ^ n / (n.factorial : ℂ)) • u n) = u 0 := by
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

theorem exponentialSeries_hasDerivAt_zero (u : ℕ → B) (R : ℝ) (hR : 0 < R)
    (h : Summable (fun n => R ^ n / (n.factorial : ℝ) * ‖u n‖)) :
    HasDerivAt (fun z : ℂ => ∑' n : ℕ, (z ^ n / (n.factorial : ℂ)) • u n) (u 1) 0 := by
  rw [hasDerivAt_iff_isLittleO]
  simp only [exponentialSeries_at_zero, sub_zero]
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  let C : ℝ := (∑' n : ℕ, R ^ (n + 2) / ((n + 2).factorial : ℝ) * ‖u (n + 2)‖) / R ^ 2
  have hn : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < R :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using hR)
  have he : ∀ᶠ z : ℂ in 𝓝 0, C * ‖z‖ < ε :=
    (isOpen_lt (continuous_const.mul continuous_norm) continuous_const).mem_nhds (by simpa using hε)
  filter_upwards [hn, he] with z hz hez
  calc
    _ ≤ (‖z‖ ^ 2 / R ^ 2) *
        ∑' n : ℕ, R ^ (n + 2) / ((n + 2).factorial : ℝ) * ‖u (n + 2)‖ :=
      exponentialSeries_remainder_bound u z R hR hz.le h
    _ = (C * ‖z‖) * ‖z‖ := by dsimp [C]; ring
    _ ≤ ε * ‖z‖ := mul_le_mul_of_nonneg_right hez.le (norm_nonneg z)

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]

theorem ambientDerivationSeries_hasDerivAt_zero (D : A →ₗ[ℂ] A) (ι : A →ₗᵢ[ℂ] B)
    (a : A) (r : ℝ) (hr : 0 < r)
    (hsum : ∀ w : ℂ, ‖w‖ < r → Summable
      (fun n => ‖(w ^ n / (n.factorial : ℂ)) • (D : A → A)^[n] a‖)) :
    HasDerivAt (fun z : ℂ => ambientDerivationSeries D ι z a) (ι (D a)) 0 := by
  have hR : 0 < r / 2 := half_pos hr
  have hRc : ‖((r / 2 : ℝ) : ℂ)‖ < r := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR] using half_lt_self hr
  have h := hsum ((r / 2 : ℝ) : ℂ) hRc
  have hm : Summable (fun n => (r / 2) ^ n / (n.factorial : ℝ) * ‖ι ((D ^ n) a)‖) := by
    simpa only [norm_smul, norm_div, norm_pow, Complex.norm_natCast,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, abs_of_pos hr, abs_of_pos (show (0 : ℝ) < 2 by norm_num),
      LinearIsometry.norm_map, Module.End.pow_apply] using h
  simpa only [pow_one] using exponentialSeries_hasDerivAt_zero (fun n => ι ((D ^ n) a)) (r / 2) hR hm

theorem ambientDerivationSeries_hasRealDerivAt_zero [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B]
    (D : A →ₗ[ℂ] A) (ι : A →ₗᵢ[ℂ] B) (a : A) (r : ℝ) (hr : 0 < r)
    (hsum : ∀ w : ℂ, ‖w‖ < r → Summable
      (fun n => ‖(w ^ n / (n.factorial : ℂ)) • (D : A → A)^[n] a‖)) :
    HasDerivAt (fun t : ℝ => ambientDerivationSeries D ι (t : ℂ) a) (ι (D a)) 0 := by
  have hd := ambientDerivationSeries_hasDerivAt_zero D ι a r hr hsum
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] using
    hd.scomp_of_eq (0 : ℝ) Complex.ofRealCLM.hasDerivAt (by simp)

end CStarAbsorption
