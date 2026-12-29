import CStarAbsorption.SemicircleHaarCoordinate
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Bounded continuous cutoffs of the semicircle quantile with equal endpoint values. -/
namespace CStarAbsorption
open MeasureTheory Filter
open scoped Topology

noncomputable def unitIntervalEndpointCutoff (n : ℕ) (u : ℝ) : ℝ :=
  max 0 (min 1 (min ((n : ℝ) * u) ((n : ℝ) * (1 - u))))

theorem unitIntervalEndpointCutoff_continuous (n : ℕ) :
    Continuous (unitIntervalEndpointCutoff n) :=
  continuous_const.max (continuous_const.min
    ((continuous_const.mul continuous_id).min
      (continuous_const.mul (continuous_const.sub continuous_id))))

theorem unitIntervalEndpointCutoff_nonneg (n : ℕ) (u : ℝ) :
    0 ≤ unitIntervalEndpointCutoff n u := le_max_left _ _

theorem unitIntervalEndpointCutoff_le_one (n : ℕ) (u : ℝ) :
    unitIntervalEndpointCutoff n u ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

theorem unitIntervalEndpointCutoff_zero (n : ℕ) :
    unitIntervalEndpointCutoff n 0 = 0 := by
  simp [unitIntervalEndpointCutoff]

theorem unitIntervalEndpointCutoff_one (n : ℕ) :
    unitIntervalEndpointCutoff n 1 = 0 := by
  simp [unitIntervalEndpointCutoff]

theorem unitIntervalEndpointCutoff_eq_one (n : ℕ) (u : ℝ)
    (hleft : 1 ≤ (n : ℝ) * u) (hright : 1 ≤ (n : ℝ) * (1 - u)) :
    unitIntervalEndpointCutoff n u = 1 := by
  simp [unitIntervalEndpointCutoff, min_eq_left (le_min hleft hright)]

noncomputable def semicircleCutoffQuantile (n : ℕ) (u : ℝ) : ℝ :=
  unitIntervalEndpointCutoff n u * semicircleQuantileReal u

theorem semicircleCutoffQuantile_continuous (n : ℕ) :
    Continuous (semicircleCutoffQuantile n) :=
  (unitIntervalEndpointCutoff_continuous n).mul semicircleQuantileReal_continuous

theorem semicircleCutoffQuantile_zero (n : ℕ) : semicircleCutoffQuantile n 0 = 0 := by
  simp [semicircleCutoffQuantile, unitIntervalEndpointCutoff_zero]

theorem semicircleCutoffQuantile_one (n : ℕ) : semicircleCutoffQuantile n 1 = 0 := by
  simp [semicircleCutoffQuantile, unitIntervalEndpointCutoff_one]

theorem semicircleCutoffQuantile_abs_le (n : ℕ) (u : ℝ) :
    |semicircleCutoffQuantile n u| ≤ 2 := by
  rw [semicircleCutoffQuantile, abs_mul,
    abs_of_nonneg (unitIntervalEndpointCutoff_nonneg n u)]
  calc
    _ ≤ unitIntervalEndpointCutoff n u * 2 :=
      mul_le_mul_of_nonneg_left (abs_le.mpr (semicircleQuantileReal_bounds u))
        (unitIntervalEndpointCutoff_nonneg n u)
    _ ≤ 2 := by nlinarith [unitIntervalEndpointCutoff_le_one n u]

noncomputable def semicircleCircleCutoff (n : ℕ) : UnitAddCircle → ℝ :=
  AddCircle.liftIco 1 0 (semicircleCutoffQuantile n)

theorem semicircleCircleCutoff_continuous (n : ℕ) :
    Continuous (semicircleCircleCutoff n) :=
  AddCircle.liftIco_zero_continuous
    ((semicircleCutoffQuantile_zero n).trans (semicircleCutoffQuantile_one n).symm)
    (semicircleCutoffQuantile_continuous n).continuousOn

theorem semicircleCircleCutoff_abs_le (n : ℕ) (z : UnitAddCircle) :
    |semicircleCircleCutoff n z| ≤ 2 :=
  semicircleCutoffQuantile_abs_le n _

theorem semicircleCircleCutoff_coe (n : ℕ) (u : ℝ) (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    semicircleCircleCutoff n (u : UnitAddCircle) = semicircleCutoffQuantile n u :=
  AddCircle.liftIco_zero_coe_apply hu

theorem unitIntervalEndpointCutoff_eventually_eq_one (u : ℝ)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ n : ℕ in Filter.atTop, unitIntervalEndpointCutoff n u = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / u) (1 / (1 - u)))
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hnR : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  apply unitIntervalEndpointCutoff_eq_one
  · exact (div_le_iff₀ hu.1).mp ((le_max_left _ _).trans (hN.le.trans hnR))
  · exact (div_le_iff₀ (by linarith [hu.2] : 0 < 1 - u)).mp
      ((le_max_right _ _).trans (hN.le.trans hnR))

theorem semicircleCutoffQuantile_eventually_eq (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ n : ℕ in Filter.atTop, semicircleCutoffQuantile n u = semicircleQuantileReal u := by
  filter_upwards [unitIntervalEndpointCutoff_eventually_eq_one u hu] with n hn
  simp [semicircleCutoffQuantile, hn]

theorem semicircleCutoffQuantile_error_bound (n : ℕ) (u : ℝ) :
    |semicircleCutoffQuantile n u - semicircleQuantileReal u| ≤ 4 := by
  calc
    _ ≤ |semicircleCutoffQuantile n u| + |semicircleQuantileReal u| := abs_sub _ _
    _ ≤ 4 := by
      linarith [semicircleCutoffQuantile_abs_le n u,
        abs_le.mpr (semicircleQuantileReal_bounds u)]

theorem semicircleCutoffQuantile_sq_error_bound (n : ℕ) (u : ℝ) :
    ‖(semicircleCutoffQuantile n u - semicircleQuantileReal u) ^ 2‖ ≤ 16 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h := (sq_le_sq₀ (abs_nonneg (semicircleCutoffQuantile n u - semicircleQuantileReal u))
    (by norm_num : (0 : ℝ) ≤ 4)).mpr (semicircleCutoffQuantile_error_bound n u)
  norm_num only [sq_abs, show (4 : ℝ) ^ 2 = 16 by norm_num] at h
  exact h

theorem uniformUnitInterval_ae_interior :
    ∀ᵐ u ∂uniformUnitInterval, u ∈ Set.Ioo (0 : ℝ) 1 := by
  change ∀ᵐ u ∂volume.restrict (Set.Ioc (0 : ℝ) 1), u ∈ Set.Ioo (0 : ℝ) 1
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    (volume.restrict (Set.Ioc (0 : ℝ) 1)).ae_ne 1] with u hu hne
  exact ⟨hu.1, lt_of_le_of_ne hu.2 hne⟩

theorem semicircleCutoffQuantile_sq_error_ae_tendsto :
    ∀ᵐ u ∂uniformUnitInterval,
      Tendsto (fun n : ℕ => (semicircleCutoffQuantile n u - semicircleQuantileReal u) ^ 2)
        atTop (𝓝 0) := by
  filter_upwards [uniformUnitInterval_ae_interior] with u hu
  apply tendsto_const_nhds.congr'
  filter_upwards [semicircleCutoffQuantile_eventually_eq u hu] with n hn
  simp [hn]

theorem semicircleCutoffQuantile_integral_sq_error_tendsto :
    Tendsto (fun n : ℕ => ∫ u,
      (semicircleCutoffQuantile n u - semicircleQuantileReal u) ^ 2 ∂uniformUnitInterval)
      atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := uniformUnitInterval)
    (F := fun n u => (semicircleCutoffQuantile n u - semicircleQuantileReal u) ^ 2)
    (f := fun _ => (0 : ℝ)) (fun _ => (16 : ℝ))
    (fun n => ((semicircleCutoffQuantile_continuous n).sub
      semicircleQuantileReal_continuous).pow 2 |>.aestronglyMeasurable)
    (integrable_const 16)
    (fun n => Filter.Eventually.of_forall (semicircleCutoffQuantile_sq_error_bound n))
    semicircleCutoffQuantile_sq_error_ae_tendsto
  simpa using h

theorem semicircleCircleCutoff_integral_sq_error (n : ℕ) :
    (∫ x, (semicircleCircleCutoff n (semicircleHaarCoordinate x) - x) ^ 2 ∂semicircleMeasure) =
      ∫ u, (semicircleCutoffQuantile n u - semicircleQuantileReal u) ^ 2
        ∂uniformUnitInterval := by
  rw [← semicircleQuantileReal_integral_measure
    (fun x => (semicircleCircleCutoff n (semicircleHaarCoordinate x) - x) ^ 2)
    (((semicircleCircleCutoff_continuous n).comp
      semicircleHaarCoordinate_continuous).sub continuous_id |>.pow 2)]
  apply integral_congr_ae
  filter_upwards [uniformUnitInterval_ae_interior] with u hu
  rw [semicircleHaarCoordinate,
    semicircleUniformCoordinate_quantile u ⟨hu.1.le, hu.2.le⟩,
    semicircleCircleCutoff_coe n u ⟨hu.1.le, hu.2⟩]

theorem semicircleCircleCutoff_integral_sq_error_tendsto :
    Tendsto (fun n : ℕ => ∫ x,
      (semicircleCircleCutoff n (semicircleHaarCoordinate x) - x) ^ 2 ∂semicircleMeasure)
      atTop (𝓝 0) := by
  simp_rw [semicircleCircleCutoff_integral_sq_error]
  exact semicircleCutoffQuantile_integral_sq_error_tendsto

end CStarAbsorption
