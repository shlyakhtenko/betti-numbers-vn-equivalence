import CStarAbsorption.MomentCutoff
import Mathlib.Topology.Algebra.Order.Field

/-! # Scalar polynomial majorants for positive resolvents -/
namespace CStarAbsorption

/-- A fixed polynomial, later applied to the normalized positive prefix operator. -/
noncomputable def resolventCutoff (N : ℕ) (s : ℝ) : ℝ := (1 - s / 4)^N

theorem resolventCutoff_continuous (N : ℕ) : Continuous (resolventCutoff N) := by
  unfold resolventCutoff
  fun_prop

theorem resolventCutoff_zero (N : ℕ) : resolventCutoff N 0 = 1 := by
  simp [resolventCutoff]

theorem resolventCutoff_near_zero (N : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 4 ∧ ∀ s ∈ Set.Icc 0 ε,
      (1 : ℝ)/2 ≤ (resolventCutoff N s)^2 := by
  have h : ∀ᶠ s in nhds (0 : ℝ), (1 : ℝ)/2 < (resolventCutoff N s)^2 :=
    (resolventCutoff_continuous N |>.pow 2).continuousAt.eventually
      (eventually_gt_nhds (by norm_num [resolventCutoff_zero]))
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨min (δ/2) 1, lt_min (by positivity) (by norm_num), ?_, ?_⟩
  · exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  · intro s hs
    apply (hd ?_).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact lt_of_le_of_lt (hs.2.trans (min_le_left _ _)) (by linarith)

theorem resolvent_scalar_majorant (N : ℕ) (ε t s : ℝ)
    (hε : 0 < ε) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hcut : ∀ x ∈ Set.Icc 0 ε, (1 : ℝ)/2 ≤ (resolventCutoff N x)^2) :
    (1 + t*s)⁻¹ ≤ 2*(resolventCutoff N s)^2 + (1 + t*ε)⁻¹ := by
  by_cases h : s ≤ ε
  · have hsmall := hcut s ⟨hs,h⟩
    have hr : (1+t*s)⁻¹ ≤ (1 : ℝ) := by
      apply inv_le_one_of_one_le₀
      nlinarith
    have he : 0 ≤ (1+t*ε)⁻¹ := inv_nonneg.mpr (by positivity)
    linarith
  · have hr : (1+t*s)⁻¹ ≤ (1+t*ε)⁻¹ := by
      apply inv_anti₀ (by positivity)
      exact add_le_add_right (mul_le_mul_of_nonneg_left (le_of_not_ge h) ht) 1
    nlinarith [sq_nonneg (resolventCutoff N s)]

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem resolvent_cfc_majorant (a : B) (ha : 0 ≤ a) (N : ℕ) (ε t : ℝ)
    (hε : 0 < ε) (ht : 0 ≤ t)
    (hcut : ∀ x ∈ Set.Icc 0 ε, (1 : ℝ)/2 ≤ (resolventCutoff N x)^2) :
    cfc (fun s : ℝ => (1+t*s)⁻¹) a ≤
      (2 : ℝ) • (cfc (resolventCutoff N) a)^2 +
        algebraMap ℝ B ((1+t*ε)⁻¹) := by
  have hsa : IsSelfAdjoint a := .of_nonneg ha
  have hf : ContinuousOn (fun s : ℝ => (1+t*s)⁻¹) (spectrum ℝ a) := by
    apply ContinuousOn.inv₀ (by fun_prop)
    intro s hs
    have hs0 := spectrum_nonneg_of_nonneg ha hs
    positivity
  have hg : Continuous (fun s : ℝ => 2*(resolventCutoff N s)^2) := by
    exact continuous_const.mul ((resolventCutoff_continuous N).pow 2)
  have h := (cfc_le_iff (fun s : ℝ => (1+t*s)⁻¹)
    (fun s : ℝ => 2*(resolventCutoff N s)^2 + (1+t*ε)⁻¹) a hf
    (hg.add continuous_const).continuousOn hsa).mpr (fun s hs =>
      resolvent_scalar_majorant N ε t s hε ht (spectrum_nonneg_of_nonneg ha hs) hcut)
  rw [cfc_add a _ _ hg.continuousOn continuous_const.continuousOn,
    cfc_const_mul _ _ _ ((resolventCutoff_continuous N).pow 2).continuousOn,
    cfc_pow _ _ _ (resolventCutoff_continuous N).continuousOn hsa,
    cfc_const _ _ hsa] at h
  exact h

theorem resolvent_cfc_eq_inverse (a : B) (ha : 0 ≤ a) (t : ℝ) (ht : 0 ≤ t) :
    cfc (fun s : ℝ => (1+t*s)⁻¹) a = Ring.inverse (1 + t • a) := by
  have hsa : IsSelfAdjoint a := .of_nonneg ha
  have hn : ∀ s ∈ spectrum ℝ a, (1+t*s : ℝ) ≠ 0 := by
    intro s hs
    have hs0 := spectrum_nonneg_of_nonneg ha hs
    positivity
  rw [cfc_inv _ _ hn (by fun_prop) hsa, cfc_const_add _ _ _ (by fun_prop) hsa,
    cfc_const_mul_id _ _ hsa]
  simp

theorem resolvent_inverse_majorant (a : B) (ha : 0 ≤ a) (N : ℕ) (ε t : ℝ)
    (hε : 0 < ε) (ht : 0 ≤ t)
    (hcut : ∀ x ∈ Set.Icc 0 ε, (1 : ℝ)/2 ≤ (resolventCutoff N x)^2) :
    Ring.inverse (1+t • a) ≤ (2 : ℝ) • (cfc (resolventCutoff N) a)^2 +
      algebraMap ℝ B ((1+t*ε)⁻¹) := by
  rw [← resolvent_cfc_eq_inverse a ha t ht]
  exact resolvent_cfc_majorant a ha N ε t hε ht hcut

theorem resolvent_inverse_nonneg (a : B) (ha : 0 ≤ a) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ Ring.inverse (1+t • a) := by
  rw [← resolvent_cfc_eq_inverse a ha t ht]
  apply cfc_nonneg
  intro s hs
  have hs0 := spectrum_nonneg_of_nonneg ha hs
  positivity

open scoped ComplexOrder in
theorem resolvent_trace_majorant (φ : FaithfulTracialState B)
    (a : B) (ha : 0 ≤ a) (N : ℕ) (ε t : ℝ) (hε : 0 < ε) (ht : 0 ≤ t)
    (hcut : ∀ x ∈ Set.Icc 0 ε, (1 : ℝ)/2 ≤ (resolventCutoff N x)^2) :
    (φ.positiveMap (Ring.inverse (1+t • a))).re ≤
      2*(φ.positiveMap ((cfc (resolventCutoff N) a)^2)).re + (1+t*ε)⁻¹ := by
  have h := (Complex.le_def.mp (φ.positiveMap.monotone
    (resolvent_inverse_majorant a ha N ε t hε ht hcut))).1
  change _ ≤ (φ.positiveMap.toLinearMap
    ((2 : ℝ) • (cfc (resolventCutoff N) a)^2 + algebraMap ℝ B ((1+t*ε)⁻¹))).re at h
  rw [map_add, Algebra.algebraMap_eq_smul_one,
    φ.positiveMap.toLinearMap.map_smul_of_tower,
    φ.positiveMap.toLinearMap.map_smul_of_tower] at h
  have hn : φ.positiveMap.toLinearMap 1 = 1 := φ.normalized
  simpa only [hn, Complex.add_re,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im, mul_one, mul_zero, zero_mul, sub_zero] using h

open Filter in
theorem cutoff_two_parameter_limit (r : ℕ → ℝ) (u : ℕ → ℕ → ℝ) (I : ℕ → ℝ)
    (hr : ∀ n, 0 ≤ r n)
    (hu : ∀ N, Tendsto (u N) atTop (nhds (I N)))
    (hI : Tendsto I atTop (nhds 0))
    (hbound : ∀ N, ∃ v : ℕ → ℝ, Tendsto v atTop (nhds 0) ∧
      ∀ n, r n ≤ 2*u N n + v n) : Tendsto r atTop (nhds 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun n => ha.trans_le (hr n))
  · intro b hb
    obtain ⟨N, hN⟩ := (hI.eventually (eventually_lt_nhds (show (0 : ℝ) < b/2 by
      positivity))).exists
    obtain ⟨v, hv, hrv⟩ := hbound N
    have hlim := ((hu N).const_mul 2).add hv
    have hsmall : 2*I N + 0 < b := by linarith
    filter_upwards [hlim.eventually (eventually_lt_nhds hsmall)] with n hn
    exact (hrv n).trans_lt hn

end CStarAbsorption
