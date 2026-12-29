import CStarAbsorption.FaithfulTracialState
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic

/-! # Positive spectral cutoffs for faithful-state norm detection -/
namespace CStarAbsorption

noncomputable def momentCutoff (r M x : ℝ) : ℝ := max 0 ((x - r) / (M - r))

theorem momentCutoff_continuous (r M : ℝ) : Continuous (momentCutoff r M) :=
  continuous_const.max ((continuous_id.sub continuous_const).div_const _)

theorem momentCutoff_nonneg (r M x : ℝ) : 0 ≤ momentCutoff r M x := le_max_left _ _

theorem momentCutoff_le_one (r M x : ℝ) (hr : r < M) (hx : x ≤ M) :
    momentCutoff r M x ≤ 1 := by
  apply max_le zero_le_one
  apply (div_le_one (sub_pos.mpr hr)).mpr
  linarith

theorem momentCutoff_at_edge (r M : ℝ) (hr : r < M) : momentCutoff r M M = 1 := by
  simp [momentCutoff, ne_of_gt (sub_pos.mpr hr)]

theorem momentCutoff_power_bound (r M x : ℝ) (hr : 0 ≤ r) (hrM : r < M)
    (hx : 0 ≤ x) (hxM : x ≤ M) (n : ℕ) :
    r ^ n * momentCutoff r M x ≤ x ^ n := by
  by_cases hxr : x ≤ r
  · have hcut : momentCutoff r M x = 0 := by
      apply max_eq_left
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxr) (sub_pos.mpr hrM).le
    rw [hcut, mul_zero]
    exact pow_nonneg hx n
  · calc
      r ^ n * momentCutoff r M x ≤ r ^ n * 1 :=
        mul_le_mul_of_nonneg_left (momentCutoff_le_one r M x hrM hxM) (pow_nonneg hr n)
      _ ≤ x ^ n := by simpa using pow_le_pow_left₀ hr (le_of_not_ge hxr) n

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

noncomputable def spectralMomentCutoff (b : B) (r : ℝ) : B :=
  cfc (momentCutoff r ‖b‖) b

theorem spectralMomentCutoff_nonneg (b : B) (r : ℝ) : 0 ≤ spectralMomentCutoff b r := by
  exact cfc_nonneg (fun x _ => momentCutoff_nonneg r ‖b‖ x)

theorem spectralMomentCutoff_ne_zero [Nontrivial B] (b : B) (hb : 0 ≤ b)
    (r : ℝ) (hr : r < ‖b‖) : spectralMomentCutoff b r ≠ 0 := by
  intro h
  have hbsa : IsSelfAdjoint b := .of_nonneg hb
  have he : cfc (momentCutoff r ‖b‖) b = cfc (fun _ : ℝ => 0) b := by
    simpa only [spectralMomentCutoff, cfc_const_zero] using h
  have hh := eqOn_of_cfc_eq_cfc he (momentCutoff_continuous r ‖b‖).continuousOn
    continuous_const.continuousOn hbsa
  have hv := hh (CStarAlgebra.norm_mem_spectrum_of_nonneg hb)
  rw [momentCutoff_at_edge r ‖b‖ hr] at hv
  norm_num at hv

theorem spectralMomentCutoff_power_bound [Nontrivial B] (b : B) (hb : 0 ≤ b)
    (r : ℝ) (hr : 0 ≤ r) (hrb : r < ‖b‖) (n : ℕ) :
    r ^ n • spectralMomentCutoff b r ≤ b ^ n := by
  have hbsa : IsSelfAdjoint b := .of_nonneg hb
  rw [spectralMomentCutoff, ← cfc_smul (r ^ n) (momentCutoff r ‖b‖) b
    (momentCutoff_continuous r ‖b‖).continuousOn, ← cfc_pow_id (R := ℝ) b n hbsa]
  apply (cfc_le_iff _ _ b
    ((momentCutoff_continuous r ‖b‖).const_smul (r ^ n)).continuousOn
    (continuous_id.pow n).continuousOn hbsa).mpr
  intro x hx
  exact momentCutoff_power_bound r ‖b‖ x hr hrb (spectrum_nonneg_of_nonneg hb hx)
    ((Real.le_norm_self x).trans (spectrum.norm_le_norm_of_mem hx)) n

open scoped ComplexOrder

theorem faithfulState_strict_positive (φ : FaithfulTracialState B) (b : B)
    (hb : 0 ≤ b) (hne : b ≠ 0) : 0 < (φ.positiveMap b).re := by
  have hp := Complex.nonneg_iff.mp (φ.positiveMap.map_nonneg hb)
  by_contra h
  have hre : (φ.positiveMap b).re = 0 := le_antisymm (le_of_not_gt h) hp.1
  have hz : φ.positiveMap b = 0 := Complex.ext hre hp.2.symm
  obtain ⟨a, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb
  have ha := φ.faithful a hz
  exact hne (by simp [ha])

theorem faithfulState_moment_lower_bound [Nontrivial B] (φ : FaithfulTracialState B)
    (b : B) (hb : 0 ≤ b) (r : ℝ) (hr : 0 ≤ r) (hrb : r < ‖b‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * r ^ n ≤ (φ.positiveMap (b ^ n)).re := by
  refine ⟨(φ.positiveMap (spectralMomentCutoff b r)).re,
    faithfulState_strict_positive φ _ (spectralMomentCutoff_nonneg b r)
      (spectralMomentCutoff_ne_zero b hb r hrb), ?_⟩
  intro n
  have h := φ.positiveMap.monotone (spectralMomentCutoff_power_bound b hb r hr hrb n)
  have hh := (Complex.le_def.mp h).1
  change (φ.positiveMap.toLinearMap (r ^ n • spectralMomentCutoff b r)).re ≤
    (φ.positiveMap (b ^ n)).re at hh
  rw [φ.positiveMap.toLinearMap.map_smul_of_tower] at hh
  simpa only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, mul_comm] using hh

end CStarAbsorption
