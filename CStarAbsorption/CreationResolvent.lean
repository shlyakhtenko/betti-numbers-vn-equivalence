import CStarAbsorption.SemicircleTransform
import CStarAbsorption.SemicircularComplexCalculus
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Factoring the semicircular resolvent through creation operators -/
namespace CStarAbsorption
open Complementation

theorem creation_resolvent_factorization (G : Type*) [One G] (w : ℂ) :
    (1-w • star (creation G))*(1-w • creation G) =
      1-w • semicircularOperator G + (w^2) • 1 := by
  simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_smul, annihilation_creation]
  simp only [semicircularOperator, smul_add, pow_two]
  abel

theorem creation_resolvent_factor_units (G : Type*) [One G] (w : ℂ) (hw : ‖w‖ < 1) :
    IsUnit (1-w • creation G) ∧ IsUnit (1-w • star (creation G)) := by
  constructor
  · apply isUnit_one_sub_of_norm_lt_one
    simpa only [norm_smul, creation_norm, mul_one] using hw
  · apply isUnit_one_sub_of_norm_lt_one
    rw [norm_smul, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint.norm_map, creation_norm, mul_one]
    exact hw

theorem annihilation_factor_inverse_vacuum (G : Type*) [One G] (w : ℂ) (hw : ‖w‖ < 1) :
    Ring.inverse (1-w • star (creation G)) (vacuum G) = vacuum G := by
  have hu := (creation_resolvent_factor_units G w hw).2
  have he : (1-w • star (creation G)) (vacuum G) = vacuum G := by
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.smul_apply, vacuum, annihilation_singleton, smul_zero, sub_zero]
  have h := congrArg (fun A => A (vacuum G)) (Ring.inverse_mul_cancel _ hu)
  simpa only [ContinuousLinearMap.mul_apply, he, ContinuousLinearMap.one_apply] using h

theorem vacuum_creation_mul_zero (G : Type*) [One G]
    (A : ListHilbert G →L[ℂ] ListHilbert G) : vacuumFunctional (creation G*A) = 0 := by
  change inner ℂ (vacuum G) (creation G (A (vacuum G))) = 0
  rw [← ContinuousLinearMap.adjoint_inner_left]
  simp only [← ContinuousLinearMap.star_eq_adjoint, vacuum, annihilation_singleton, inner_zero_left]

theorem creation_factor_inverse_vacuum_value (G : Type*) [One G] (w : ℂ) (hw : ‖w‖ < 1) :
    vacuumFunctional (Ring.inverse (1-w • creation G)) = 1 := by
  have hu := (creation_resolvent_factor_units G w hw).1
  have h := congrArg (vacuumFunctionalCLM G) (Ring.mul_inverse_cancel _ hu)
  rw [sub_mul, one_mul, smul_mul_assoc, map_sub, map_smul] at h
  change vacuumFunctional (Ring.inverse (1-w • creation G)) -
    w • vacuumFunctional (creation G * Ring.inverse (1-w • creation G)) = vacuumFunctional 1 at h
  simpa only [vacuum_creation_mul_zero, smul_zero, sub_zero, vacuumFunctional_one] using h

theorem semicircular_quadratic_isUnit (G : Type*) [One G] (w : ℂ) (hw : ‖w‖ < 1) :
    IsUnit (1-w • semicircularOperator G + (w^2) • 1) := by
  rw [← creation_resolvent_factorization]
  exact (creation_resolvent_factor_units G w hw).2.mul
    (creation_resolvent_factor_units G w hw).1

theorem semicircular_quadratic_inverse_vacuum (G : Type*) [One G] (w : ℂ) (hw : ‖w‖ < 1) :
    vacuumFunctional (Ring.inverse (1-w • semicircularOperator G + (w^2) • 1)) = 1 := by
  rw [← creation_resolvent_factorization, Ring.inverse_mul
    (Or.inl (creation_resolvent_factor_units G w hw).2)]
  change inner ℂ (vacuum G)
    (Ring.inverse (1-w • creation G)
      (Ring.inverse (1-w • star (creation G)) (vacuum G))) = 1
  rw [annihilation_factor_inverse_vacuum G w hw]
  exact creation_factor_inverse_vacuum_value G w hw

noncomputable def semicircleResolventFunction (z : ℂ) (hz : 0 < z.im) : C(ℝ, ℂ) :=
  ⟨fun y => (z-(y : ℂ))⁻¹, upperHalfPlane_resolvent_continuous z hz⟩

noncomputable def semicircleResolventUnit (z : ℂ) (hz : 0 < z.im) : C(SemicircleInterval, ℂ)ˣ where
  val := z • 1 - semicircleComplexCoordinate
  inv := (semicircleResolventFunction z hz).restrict (Set.Icc (-2 : ℝ) 2)
  val_inv := by
    ext x
    simp only [ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      ContinuousMap.one_apply, smul_eq_mul, mul_one]
    change (z-(x.val : ℂ))*(z-(x.val : ℂ))⁻¹ = 1
    exact mul_inv_cancel₀ (upperHalfPlane_sub_real_ne_zero z hz x.val)
  inv_val := by
    ext x
    simp only [ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      ContinuousMap.one_apply, smul_eq_mul, mul_one]
    change (z-(x.val : ℂ))⁻¹*(z-(x.val : ℂ)) = 1
    exact inv_mul_cancel₀ (upperHalfPlane_sub_real_ne_zero z hz x.val)

theorem semicircular_resolvent_unit_value (G : Type*) [One G] (z : ℂ) (hz : 0 < z.im) :
    ((semicircleResolventUnit z hz).map (semicircularComplexCalculus G).toMonoidHom).val =
      z • 1 - semicircularOperator G := by
  change semicircularComplexCalculus G (z • 1 - semicircleComplexCoordinate) = _
  rw [map_sub, map_smul, map_one, semicircularComplexCalculus_coordinate]

theorem semicircular_resolvent_isUnit (G : Type*) [One G] (z : ℂ) (hz : 0 < z.im) :
    IsUnit (z • 1 - semicircularOperator G) :=
  ⟨(semicircleResolventUnit z hz).map (semicircularComplexCalculus G).toMonoidHom,
    semicircular_resolvent_unit_value G z hz⟩

theorem semicircular_resolvent_vacuum_integral (G : Type*) [Group G] (z : ℂ) (hz : 0 < z.im) :
    vacuumFunctional (Ring.inverse (z • 1 - semicircularOperator G)) = semicircleTransform z := by
  rw [← semicircular_resolvent_unit_value G z hz, Ring.inverse_unit]
  change vacuumFunctional (semicircularComplexCalculus G
    ((semicircleResolventFunction z hz).restrict (Set.Icc (-2 : ℝ) 2))) = _
  exact semicircularComplexCalculus_vacuum_restrict G (semicircleResolventFunction z hz)

theorem semicircleTransform_of_disk_parameter (z w : ℂ) (hz : 0 < z.im)
    (hw : ‖w‖ < 1) (hw0 : w ≠ 0) (hzw : z = w+w⁻¹) : semicircleTransform z = w := by
  let S := semicircularOperator Unit
  let Q := 1-w • S + (w^2) • 1
  have hscale : w • (z • (1 : ListHilbert Unit →L[ℂ] ListHilbert Unit) - S) = Q := by
    rw [hzw, smul_sub, smul_smul]
    have he : w*(w+w⁻¹) = w^2+1 := by rw [mul_add, mul_inv_cancel₀ hw0, pow_two]
    rw [he, add_smul, one_smul]
    dsimp only [Q]
    abel
  have hu := semicircular_resolvent_isUnit Unit z hz
  have hQ := semicircular_quadratic_isUnit Unit w hw
  have hi : Ring.inverse (z • (1 : ListHilbert Unit →L[ℂ] ListHilbert Unit)-S) =
      w • Ring.inverse Q := by
    have hmul : (z • (1 : ListHilbert Unit →L[ℂ] ListHilbert Unit)-S) *
        (w • Ring.inverse Q) = 1 := by
      rw [mul_smul_comm, ← smul_mul_assoc, hscale]
      exact Ring.mul_inverse_cancel _ hQ
    have hh := (Ring.inverse_mul_eq_iff_eq_mul _ 1 (w • Ring.inverse Q) hu).mpr hmul.symm
    simpa only [mul_one] using hh
  rw [← semicircular_resolvent_vacuum_integral Unit z hz, hi]
  change (vacuumFunctionalCLM Unit) (w • Ring.inverse Q) = w
  rw [map_smul]
  have hvalue : vacuumFunctionalCLM Unit (Ring.inverse Q) = 1 :=
    semicircular_quadratic_inverse_vacuum Unit w hw
  rw [hvalue, smul_eq_mul, mul_one]

end CStarAbsorption
