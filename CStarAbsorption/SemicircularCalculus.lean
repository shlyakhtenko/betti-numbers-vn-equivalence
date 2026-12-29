import CStarAbsorption.SemicircleDensity
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! # Continuous functions on the semicircle interval -/

namespace CStarAbsorption

open Complementation MeasureTheory
open scoped CStarAlgebra

abbrev SemicircleInterval := Set.Icc (-2 : ℝ) 2

theorem listHilbert_nontrivial (G : Type*) [One G] : Nontrivial (ListHilbert G) :=
  ⟨⟨vacuum G, 0, by
    intro h
    have hn := vacuum_norm G
    simp [h] at hn⟩⟩

attribute [local instance] listHilbert_nontrivial

theorem semicircular_real_spectrum_subset (G : Type*) [One G] :
    spectrum ℝ (semicircularOperator G) ⊆ Set.Icc (-2 : ℝ) 2 := by
  intro x hx
  have hn := (spectrum.norm_le_norm_of_mem hx).trans (semicircularOperator_norm_le G)
  rw [Real.norm_eq_abs, abs_le] at hn
  exact hn

theorem listOperator_isometricCFC (G : Type*) [One G] :
    IsometricContinuousFunctionalCalculus ℝ (ListHilbert G →L[ℂ] ListHilbert G) IsSelfAdjoint :=
  IsSelfAdjoint.instIsometricContinuousFunctionalCalculus

attribute [local instance] listOperator_isometricCFC

noncomputable def semicircularCalculus (G : Type*) [One G] :
    C(SemicircleInterval, ℝ) →⋆ₐ[ℝ] (ListHilbert G →L[ℂ] ListHilbert G) :=
  cfcHomSuperset (show IsSelfAdjoint (semicircularOperator G) from
    semicircularOperator_selfadjoint G) (semicircular_real_spectrum_subset G)

theorem semicircularCalculus_continuous (G : Type*) [One G] :
    Continuous (semicircularCalculus G) :=
  cfcHomSuperset_continuous _ _

theorem semicircularCalculus_id (G : Type*) [One G] :
    semicircularCalculus G (ContinuousMap.restrict (Set.Icc (-2 : ℝ) 2)
      (ContinuousMap.id ℝ)) = semicircularOperator G :=
  cfcHomSuperset_id _ _

theorem semicircularCalculus_polynomial (G : Type*) [One G] (p : Polynomial ℝ) :
    semicircularCalculus G (Polynomial.toContinuousMapOnAlgHom (Set.Icc (-2 : ℝ) 2) p) =
      Polynomial.aeval (semicircularOperator G) p := by
  have h : (semicircularCalculus G).toAlgHom.comp
      (Polynomial.toContinuousMapOnAlgHom (Set.Icc (-2 : ℝ) 2)) =
        Polynomial.aeval (semicircularOperator G) := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, StarAlgHom.coe_toAlgHom,
      Polynomial.toContinuousMapOnAlgHom_apply, Polynomial.toContinuousMapOn_X_eq_restrict_id,
      semicircularCalculus_id, Polynomial.aeval_X]
  exact DFunLike.congr_fun h p

theorem interval_polynomials_dense :
    DenseRange (Polynomial.toContinuousMapOnAlgHom (Set.Icc (-2 : ℝ) 2)) := by
  rw [DenseRange, dense_iff_closure_eq, ← polynomialFunctions_coe]
  exact congrArg (fun s : Subalgebra ℝ C(SemicircleInterval, ℝ) => (s : Set C(SemicircleInterval, ℝ)))
    (polynomialFunctions.topologicalClosure (Set.Icc (-2 : ℝ) 2))

noncomputable def semicircleAnglePoint : C(ℝ, SemicircleInterval) where
  toFun θ := ⟨2 * Real.cos θ, by
    constructor
    · nlinarith [Real.neg_one_le_cos θ]
    · nlinarith [Real.cos_le_one θ]⟩
  continuous_toFun := by fun_prop

noncomputable def semicircleIntervalMeasure : Measure SemicircleInterval :=
  semicircleAngleMeasure.map semicircleAnglePoint

theorem semicircleIntervalMeasure_probability : IsProbabilityMeasure semicircleIntervalMeasure :=
  Measure.isProbabilityMeasure_map semicircleAnglePoint.continuous.aemeasurable

attribute [instance] semicircleIntervalMeasure_probability

theorem interval_function_integrable (f : C(SemicircleInterval, ℝ)) :
    Integrable f semicircleIntervalMeasure :=
  (BoundedContinuousFunction.mkOfCompact f).integrable _

noncomputable def semicircleIntervalIntegral : C(SemicircleInterval, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, f x ∂semicircleIntervalMeasure
      map_add' := fun f g => integral_add (interval_function_integrable f)
        (interval_function_integrable g)
      map_smul' := fun c f => integral_smul c f }
    1 (fun f => by
      simpa only [one_mul, BoundedContinuousFunction.norm_mkOfCompact] using
        (BoundedContinuousFunction.mkOfCompact f).norm_integral_le_norm semicircleIntervalMeasure)

theorem semicircleIntervalIntegral_apply (f : C(SemicircleInterval, ℝ)) :
    semicircleIntervalIntegral f = ∫ x, f x ∂semicircleIntervalMeasure := rfl

theorem semicircleIntervalIntegral_angular (f : C(SemicircleInterval, ℝ)) :
    semicircleIntervalIntegral f =
      ∫ θ in (0 : ℝ)..Real.pi, semicircleAngleWeight θ * f (semicircleAnglePoint θ) := by
  rw [semicircleIntervalIntegral_apply, semicircleIntervalMeasure,
    integral_map semicircleAnglePoint.continuous.aemeasurable f.continuous.aestronglyMeasurable]
  have hw : Measurable (fun θ => ENNReal.ofReal (semicircleAngleWeight θ)) :=
    ENNReal.measurable_ofReal.comp continuous_semicircleAngleWeight.measurable
  rw [semicircleAngleMeasure, integral_withDensity_eq_integral_toReal_smul hw
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (semicircleAngleWeight_nonneg _), smul_eq_mul]
  exact (intervalIntegral.integral_of_le Real.pi_pos.le).symm

theorem real_polynomial_vacuum_angular {G : Type*} [One G] (p : Polynomial ℝ) :
    vacuumFunctional (Polynomial.aeval (semicircularOperator G) p) =
      ((∫ θ in (0 : ℝ)..Real.pi,
        semicircleAngleWeight θ * p.eval (2 * Real.cos θ)) : ℝ) := by
  rw [Polynomial.aeval_eq_aeval_map
    (φ := algebraMap ℝ ℂ) (IsScalarTower.algebraMap_eq ℝ ℂ _).symm,
    polynomial_vacuum_angular_integral, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  have he : (p.map (algebraMap ℝ ℂ)).eval (2 * Complex.cos θ) =
      ((p.eval (2 * Real.cos θ) : ℝ) : ℂ) := by
    have h := Polynomial.eval_map_apply (p := p) (algebraMap ℝ ℂ) (2 * Real.cos θ)
    change (p.map (algebraMap ℝ ℂ)).eval ((2 * Real.cos θ : ℝ) : ℂ) =
      ((p.eval (2 * Real.cos θ) : ℝ) : ℂ) at h
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos] using h
  rw [he]
  simp only [semicircleAngleWeight, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.ofReal_pow, Complex.ofReal_sin]
  ring

/-- The vacuum law extends to all real continuous functions on the full semicircle interval. -/
theorem semicircularCalculus_vacuum (G : Type*) [One G] (f : C(SemicircleInterval, ℝ)) :
    vacuumFunctional (semicircularCalculus G f) = (semicircleIntervalIntegral f : ℂ) := by
  refine interval_polynomials_dense.induction_on f ?_ ?_
  · exact isClosed_eq ((vacuumFunctionalCLM G).continuous.comp
      (semicircularCalculus_continuous G))
      (Complex.continuous_ofReal.comp semicircleIntervalIntegral.continuous)
  · intro p
    rw [semicircularCalculus_polynomial, real_polynomial_vacuum_angular,
      semicircleIntervalIntegral_angular]
    rfl

theorem semicircularCalculus_vacuum_restrict (G : Type*) [One G] (f : C(ℝ, ℝ)) :
    vacuumFunctional (semicircularCalculus G (f.restrict (Set.Icc (-2 : ℝ) 2))) =
      ((∫ x, f x ∂semicircleMeasure) : ℝ) := by
  rw [semicircularCalculus_vacuum, semicircleIntervalIntegral_angular,
    integral_semicircleMeasure_real f f.continuous]
  rfl

theorem semicircularCalculus_vacuum_density (G : Type*) [One G] (f : C(ℝ, ℝ)) :
    vacuumFunctional (semicircularCalculus G (f.restrict (Set.Icc (-2 : ℝ) 2))) =
      ((∫ x in (-2 : ℝ)..2, f x * semicircleDensity x) : ℝ) := by
  rw [semicircularCalculus_vacuum_restrict, semicircleMeasure_eq_density,
    integral_semicircleDensityMeasure]

end CStarAbsorption
