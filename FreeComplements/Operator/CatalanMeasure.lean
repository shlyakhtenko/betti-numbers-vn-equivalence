import CStarAbsorption.SemicircularIntegral

/-! # P04: the concrete quarter-angle Catalan-moment probability measure -/

namespace FreeComplements
open MeasureTheory

noncomputable def catalanAngleWeight (θ : ℝ) : ℝ := (4 / Real.pi) * Real.cos θ ^ 2

theorem catalanAngleWeight_nonneg (θ : ℝ) : 0 ≤ catalanAngleWeight θ := by
  unfold catalanAngleWeight
  positivity

theorem continuous_catalanAngleWeight : Continuous catalanAngleWeight := by
  unfold catalanAngleWeight
  fun_prop

theorem integral_catalanAngleWeight :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), catalanAngleWeight θ) = 1 := by
  unfold catalanAngleWeight
  rw [intervalIntegral.integral_const_mul, integral_cos_sq]
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero,
    zero_mul, mul_zero, sub_zero, zero_add]
  field_simp
  norm_num

theorem integrable_catalanAngleWeight :
    Integrable catalanAngleWeight (volume.restrict (Set.Ioc 0 (Real.pi / 2))) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)).mp
    (continuous_catalanAngleWeight.intervalIntegrable _ _)

noncomputable def catalanAngleMeasure : Measure ℝ :=
  (volume.restrict (Set.Ioc 0 (Real.pi / 2))).withDensity
    (fun θ => ENNReal.ofReal (catalanAngleWeight θ))

theorem catalanAngleMeasure_probability : IsProbabilityMeasure catalanAngleMeasure where
  measure_univ := by
    simp only [catalanAngleMeasure, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_catalanAngleWeight
      (Filter.Eventually.of_forall catalanAngleWeight_nonneg)]
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
      integral_catalanAngleWeight]
    exact ENNReal.ofReal_one

attribute [instance] catalanAngleMeasure_probability

noncomputable def catalanMeasure : Measure ℝ :=
  catalanAngleMeasure.map (fun θ : ℝ => 4 * Real.sin θ ^ 2)

theorem catalanMeasure_probability : IsProbabilityMeasure catalanMeasure :=
  Measure.isProbabilityMeasure_map (by fun_prop)

attribute [instance] catalanMeasure_probability

theorem catalanAngleMeasure_ae_bounds :
    ∀ᵐ θ ∂catalanAngleMeasure, θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) := by
  unfold catalanAngleMeasure
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem measurableSet_Ioc)

theorem catalanMeasure_ae_bounds : ∀ᵐ x ∂catalanMeasure, x ∈ Set.Icc (0 : ℝ) 4 := by
  rw [catalanMeasure, ae_map_iff (p := fun x : ℝ => x ∈ Set.Icc (0 : ℝ) 4)
    (by fun_prop) measurableSet_Icc]
  apply Filter.Eventually.of_forall
  intro θ
  have hs := abs_le.mp (Real.abs_sin_le_one θ)
  constructor
  · positivity
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (by linarith : 0 ≤ 1 + Real.sin θ)]

theorem catalanMeasure_ae_ne_zero : ∀ᵐ x ∂catalanMeasure, x ≠ 0 := by
  rw [catalanMeasure, ae_map_iff (by fun_prop) (by measurability)]
  filter_upwards [catalanAngleMeasure_ae_bounds] with θ hθ
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by
    have := Real.pi_pos
    linarith [hθ.2])
  positivity

theorem catalanMeasure_singleton_zero : catalanMeasure {0} = 0 := by
  simpa only [ae_iff, not_not, Set.setOf_eq_eq_singleton] using catalanMeasure_ae_ne_zero

theorem integral_catalanMeasure_real (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x, f x ∂catalanMeasure) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), catalanAngleWeight θ * f (4 * Real.sin θ ^ 2) := by
  have hw : Measurable (fun θ => ENNReal.ofReal (catalanAngleWeight θ)) :=
    ENNReal.measurable_ofReal.comp continuous_catalanAngleWeight.measurable
  rw [catalanMeasure, integral_map (by fun_prop) hf.aestronglyMeasurable,
    catalanAngleMeasure, integral_withDensity_eq_integral_toReal_smul hw
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (catalanAngleWeight_nonneg _), smul_eq_mul]
  exact (intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)).symm


theorem catalanMomentIntegrand_hasDerivAt (r : ℕ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin t ^ (2 * r + 1) * Real.cos t ^ 3)
      (((2 * r + 1 : ℕ) : ℝ) * (Real.sin θ ^ (2 * r) * Real.cos θ ^ 2) -
        ((2 * r + 4 : ℕ) : ℝ) * (Real.sin θ ^ (2 * (r + 1)) * Real.cos θ ^ 2)) θ := by
  have hd := ((Real.hasDerivAt_sin θ).pow (2 * r + 1)).mul
    ((Real.hasDerivAt_cos θ).pow 3)
  convert hd using 1
  simp only [Nat.add_sub_cancel, Nat.reduceSub, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one, show 2 * (r + 1) = 2 * r + 2 by omega, pow_add, Pi.pow_apply, pow_one]
  have ht := Real.sin_sq_add_cos_sq θ
  have he := congrArg (fun x : ℝ => x * Real.sin θ ^ (2 * r) * Real.cos θ ^ 2) ht
  dsimp at he
  linear_combination -(2 * (r : ℝ) + 1) * he


noncomputable def catalanAngularMoment (r : ℕ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * r) * Real.cos θ ^ 2

theorem catalanAngularMoment_zero : catalanAngularMoment 0 = Real.pi / 4 := by
  simp [catalanAngularMoment, integral_cos_sq]
  ring

theorem catalanAngularMoment_recurrence (r : ℕ) :
    (2 * r + 4 : ℝ) * catalanAngularMoment (r + 1) =
      (2 * r + 1 : ℝ) * catalanAngularMoment r := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := Real.pi / 2) (fun θ _ => catalanMomentIntegrand_hasDerivAt r θ)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_pow (by norm_num : (3 : ℕ) ≠ 0),
    mul_zero, Real.sin_zero, zero_pow (by omega : 2 * r + 1 ≠ 0), zero_mul, sub_self] at he
  rw [intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at he
  change _ * catalanAngularMoment r - _ * catalanAngularMoment (r + 1) = 0 at he
  push_cast at he
  linarith


theorem catalan_linear_recurrence_real (r : ℕ) :
    (r + 2 : ℝ) * (catalan (r + 1) : ℝ) = (4 * r + 2 : ℝ) * (catalan r : ℝ) := by
  have h := Nat.succ_mul_centralBinom_succ r
  rw [← succ_mul_catalan_eq_centralBinom (r + 1),
    ← succ_mul_catalan_eq_centralBinom r] at h
  have hr : (r + 1 : ℝ) ≠ 0 := by positivity
  apply (mul_left_cancel₀ hr)
  have he : (r + 1 : ℝ) * ((r + 2 : ℝ) * (catalan (r + 1) : ℝ)) =
      2 * (2 * r + 1 : ℝ) * ((r + 1 : ℝ) * (catalan r : ℝ)) := by
    exact_mod_cast h
  nlinarith [he]

noncomputable def normalizedCatalanAngularMoment (r : ℕ) : ℝ :=
  4 ^ (r + 1) / Real.pi * catalanAngularMoment r

theorem normalizedCatalanAngularMoment_recurrence (r : ℕ) :
    (r + 2 : ℝ) * normalizedCatalanAngularMoment (r + 1) =
      (4 * r + 2 : ℝ) * normalizedCatalanAngularMoment r := by
  have h := catalanAngularMoment_recurrence r
  unfold normalizedCatalanAngularMoment
  rw [show r + 1 + 1 = (r + 1) + 1 by rfl, pow_succ]
  field_simp
  linear_combination 2 * h

theorem normalizedCatalanAngularMoment_eq_catalan (r : ℕ) :
    normalizedCatalanAngularMoment r = (catalan r : ℝ) := by
  induction r with
  | zero =>
    simp [normalizedCatalanAngularMoment, catalanAngularMoment_zero, Real.pi_ne_zero]
  | succ r ih =>
    apply mul_left_cancel₀ (by positivity : (r + 2 : ℝ) ≠ 0)
    rw [normalizedCatalanAngularMoment_recurrence, ih, catalan_linear_recurrence_real]

theorem catalanMeasure_moment (r : ℕ) :
    (∫ x : ℝ, x ^ r ∂catalanMeasure) = (catalan r : ℝ) := by
  rw [integral_catalanMeasure_real _ (by fun_prop)]
  have he (θ : ℝ) : catalanAngleWeight θ * (4 * Real.sin θ ^ 2) ^ r =
      (4 ^ (r + 1) / Real.pi) * (Real.sin θ ^ (2 * r) * Real.cos θ ^ 2) := by
    rw [catalanAngleWeight, mul_pow, ← pow_mul, pow_succ]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul]
  exact normalizedCatalanAngularMoment_eq_catalan r


theorem catalanMeasure_compl_Icc : catalanMeasure (Set.Icc (0 : ℝ) 4)ᶜ = 0 :=
  ae_iff.mp catalanMeasure_ae_bounds

theorem integrable_catalanMeasure_continuous (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable f catalanMeasure := by
  have hi : IntegrableOn f (Set.Icc (0 : ℝ) 4) catalanMeasure :=
    ContinuousOn.integrableOn_compact isCompact_Icc hf.continuousOn
  simpa only [IntegrableOn, Measure.restrict_eq_self_of_ae_mem catalanMeasure_ae_bounds] using hi

theorem catalanMeasure_polynomial_integral (f : Polynomial ℝ) :
    (∫ x : ℝ, f.eval x ∂catalanMeasure) =
      ∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k * (catalan k : ℝ) := by
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [integral_finsetSum _ (fun k _ =>
    (integrable_catalanMeasure_continuous (fun x : ℝ => x ^ k) (by fun_prop)).const_mul _)]
  simp only [integral_const_mul, catalanMeasure_moment]
theorem catalanAngleMeasure_eq_closed_density : catalanAngleMeasure =
    (volume.restrict (Set.Icc (0 : ℝ) (Real.pi / 2))).withDensity
      (fun θ => ENNReal.ofReal (catalanAngleWeight θ)) := by
  rw [catalanAngleMeasure, restrict_Ioc_eq_restrict_Icc]

end FreeComplements
