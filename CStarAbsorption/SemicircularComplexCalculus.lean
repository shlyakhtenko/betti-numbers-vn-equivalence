import CStarAbsorption.SemicircleSupport

/-! # The complex continuous-function model of the semicircular factor -/

namespace CStarAbsorption

open MeasureTheory
open scoped ContinuousFunctionalCalculus CStarAlgebra

attribute [local instance] listHilbert_nontrivial listOperator_isometricCFC

theorem semicircularOperator_isStarNormal (G : Type*) [One G] :
    IsStarNormal (semicircularOperator G) :=
  (show IsSelfAdjoint (semicircularOperator G) from semicircularOperator_selfadjoint G).isStarNormal

attribute [local instance] semicircularOperator_isStarNormal

noncomputable def semicircularSpectrumHomeomorph (G : Type*) [One G] :
    spectrum ℂ (semicircularOperator G) ≃ₜ SemicircleInterval :=
  (SpectrumRestricts.homeomorph (f := ⟨Complex.re, Complex.continuous_re⟩)
    (show IsSelfAdjoint (semicircularOperator G) from
      semicircularOperator_selfadjoint G).spectrumRestricts).trans
      (Homeomorph.setCongr (semicircular_real_spectrum_eq G))

noncomputable def semicircularComplexEquiv (G : Type*) [One G] :
    C(SemicircleInterval, ℂ) ≃⋆ₐ[ℂ] StarAlgebra.elemental ℂ (semicircularOperator G) :=
  ((semicircularSpectrumHomeomorph G).compStarAlgEquiv' ℂ ℂ).trans
    (continuousFunctionalCalculus (semicircularOperator G))

theorem semicircularComplexEquiv_isometry (G : Type*) [One G] :
    Isometry (semicircularComplexEquiv G) :=
  StarAlgEquiv.isometry (semicircularComplexEquiv G)

noncomputable def semicircularComplexCalculus (G : Type*) [One G] :
    C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] (ListHilbert G →L[ℂ] ListHilbert G) :=
  (StarAlgebra.elemental ℂ (semicircularOperator G)).subtype.comp
    (semicircularComplexEquiv G : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ]
      StarAlgebra.elemental ℂ (semicircularOperator G))

theorem semicircularComplexCalculus_isometry (G : Type*) [One G] :
    Isometry (semicircularComplexCalculus G) :=
  isometry_subtype_coe.comp (semicircularComplexEquiv_isometry G)

theorem semicircularComplexCalculus_range (G : Type*) [One G] :
    Set.range (semicircularComplexCalculus G) =
      (StarAlgebra.elemental ℂ (semicircularOperator G) :
        Set (ListHilbert G →L[ℂ] ListHilbert G)) := by
  ext x
  constructor
  · rintro ⟨f, rfl⟩
    exact (semicircularComplexEquiv G f).property
  · intro hx
    obtain ⟨f, hf⟩ := (semicircularComplexEquiv G).surjective ⟨x, hx⟩
    exact ⟨f, congrArg Subtype.val hf⟩

noncomputable def semicircleComplexCoordinate : C(SemicircleInterval, ℂ) :=
  ⟨fun x => (x.1 : ℂ), Complex.continuous_ofReal.comp continuous_subtype_val⟩

theorem semicircularSpectrumHomeomorph_coordinate (G : Type*) [One G] :
    ((semicircularSpectrumHomeomorph G).compStarAlgEquiv' ℂ ℂ) semicircleComplexCoordinate =
      (ContinuousMap.id ℂ).restrict (spectrum ℂ (semicircularOperator G)) := by
  ext x
  change ((x.1.re : ℝ) : ℂ) = x.1
  exact (show IsSelfAdjoint (semicircularOperator G) from
    semicircularOperator_selfadjoint G).spectrumRestricts.rightInvOn x.2

theorem semicircularComplexCalculus_coordinate (G : Type*) [One G] :
    semicircularComplexCalculus G semicircleComplexCoordinate = semicircularOperator G := by
  change ((continuousFunctionalCalculus (semicircularOperator G))
    (((semicircularSpectrumHomeomorph G).compStarAlgEquiv' ℂ ℂ)
      semicircleComplexCoordinate) : ListHilbert G →L[ℂ] ListHilbert G) = _
  rw [semicircularSpectrumHomeomorph_coordinate, continuousFunctionalCalculus_map_id]

noncomputable def intervalComplexPolynomial : Polynomial ℂ →ₐ[ℂ] C(SemicircleInterval, ℂ) :=
  Polynomial.aeval semicircleComplexCoordinate

theorem intervalComplexPolynomial_apply (p : Polynomial ℂ) (x : SemicircleInterval) :
    intervalComplexPolynomial p x = p.eval (x.1 : ℂ) := by
  simpa only [intervalComplexPolynomial, Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id,
    ContinuousMap.evalAlgHom_apply, semicircleComplexCoordinate] using
    (Polynomial.aeval_algHom_apply (ContinuousMap.evalAlgHom ℂ ℂ x)
      semicircleComplexCoordinate p).symm

theorem semicircularComplexCalculus_polynomial (G : Type*) [One G] (p : Polynomial ℂ) :
    semicircularComplexCalculus G (intervalComplexPolynomial p) =
      Polynomial.aeval (semicircularOperator G) p := by
  have h : (semicircularComplexCalculus G).toAlgHom.comp intervalComplexPolynomial =
      Polynomial.aeval (semicircularOperator G) := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, StarAlgHom.coe_toAlgHom, intervalComplexPolynomial,
      Polynomial.aeval_X, semicircularComplexCalculus_coordinate]
  exact DFunLike.congr_fun h p

theorem semicircularComplexCalculus_range_factor (G : Type*) [Group G] :
    Set.range (semicircularComplexCalculus G) =
      closure (polynomialFactor G false : Set (ListHilbert G →L[ℂ] ListHilbert G)) := by
  rw [semicircularComplexCalculus_range, semicircular_factor_closure_eq]
  rfl

theorem intervalComplexPolynomial_dense (G : Type*) [Group G] :
    DenseRange intervalComplexPolynomial := by
  have him : semicircularComplexCalculus G '' Set.range intervalComplexPolynomial =
      (polynomialFactor G false : Set (ListHilbert G →L[ℂ] ListHilbert G)) := by
    rw [← Set.range_comp']
    simp only [semicircularComplexCalculus_polynomial]
    rfl
  intro f
  rw [(semicircularComplexCalculus_isometry G).isEmbedding.closure_eq_preimage_closure_image,
    him]
  change semicircularComplexCalculus G f ∈
    closure (polynomialFactor G false : Set (ListHilbert G →L[ℂ] ListHilbert G))
  rw [← semicircularComplexCalculus_range_factor]
  exact ⟨f, rfl⟩

theorem interval_complex_function_integrable (f : C(SemicircleInterval, ℂ)) :
    Integrable f semicircleIntervalMeasure :=
  (BoundedContinuousFunction.mkOfCompact f).integrable _

noncomputable def semicircleIntervalComplexIntegral : C(SemicircleInterval, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, f x ∂semicircleIntervalMeasure
      map_add' := fun f g => integral_add (interval_complex_function_integrable f)
        (interval_complex_function_integrable g)
      map_smul' := fun c f => integral_smul c f }
    1 (fun f => by
      simpa only [one_mul, BoundedContinuousFunction.norm_mkOfCompact] using
        (BoundedContinuousFunction.mkOfCompact f).norm_integral_le_norm semicircleIntervalMeasure)

theorem semicircleIntervalComplexIntegral_angular (f : C(SemicircleInterval, ℂ)) :
    semicircleIntervalComplexIntegral f =
      ∫ θ in (0 : ℝ)..Real.pi, semicircleAngleWeight θ • f (semicircleAnglePoint θ) := by
  change (∫ x, f x ∂semicircleIntervalMeasure) = _
  rw [semicircleIntervalMeasure,
    integral_map semicircleAnglePoint.continuous.aemeasurable f.continuous.aestronglyMeasurable]
  have hw : Measurable (fun θ => ENNReal.ofReal (semicircleAngleWeight θ)) :=
    ENNReal.measurable_ofReal.comp continuous_semicircleAngleWeight.measurable
  rw [semicircleAngleMeasure, integral_withDensity_eq_integral_toReal_smul hw
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (semicircleAngleWeight_nonneg _)]
  exact (intervalIntegral.integral_of_le Real.pi_pos.le).symm

/-- The complex interval calculus preserves the full semicircle state. -/
theorem semicircularComplexCalculus_vacuum (G : Type*) [Group G]
    (f : C(SemicircleInterval, ℂ)) :
    vacuumFunctional (semicircularComplexCalculus G f) = semicircleIntervalComplexIntegral f := by
  refine (intervalComplexPolynomial_dense G).induction_on f ?_ ?_
  · exact isClosed_eq ((vacuumFunctionalCLM G).continuous.comp
      (semicircularComplexCalculus_isometry G).continuous)
      semicircleIntervalComplexIntegral.continuous
  · intro p
    rw [semicircularComplexCalculus_polynomial, polynomial_vacuum_angular_integral,
      semicircleIntervalComplexIntegral_angular, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only
    rw [intervalComplexPolynomial_apply]
    change (2 / (Real.pi : ℂ)) *
      (p.eval (2 * Complex.cos θ) * Complex.sin θ ^ 2) =
      semicircleAngleWeight θ • p.eval ((2 * Real.cos θ : ℝ) : ℂ)
    simp only [semicircleAngleWeight, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_pow,
      Complex.ofReal_sin, Complex.ofReal_cos]
    ring

theorem semicircularComplexCalculus_vacuum_restrict (G : Type*) [Group G] (f : C(ℝ, ℂ)) :
    vacuumFunctional (semicircularComplexCalculus G (f.restrict (Set.Icc (-2 : ℝ) 2))) =
      ∫ x, f x ∂semicircleMeasure := by
  rw [semicircularComplexCalculus_vacuum, semicircleIntervalComplexIntegral_angular,
    integral_semicircleMeasure f f.continuous]
  rfl

end CStarAbsorption
