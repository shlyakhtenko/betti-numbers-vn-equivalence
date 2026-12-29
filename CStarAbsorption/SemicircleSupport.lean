import CStarAbsorption.SemicircularCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Faithfulness of interval integration and the semicircular calculus -/

namespace CStarAbsorption

open MeasureTheory
open scoped ContinuousFunctionalCalculus

theorem semicircleIntervalIntegral_square_faithful (f : C(SemicircleInterval, ℝ))
    (h : semicircleIntervalIntegral (f * f) = 0) : f = 0 := by
  let g : ℝ → ℝ := fun θ => semicircleAngleWeight θ * (f (semicircleAnglePoint θ)) ^ 2
  have hg : Continuous g := by
    exact continuous_semicircleAngleWeight.mul
      ((f.continuous.comp semicircleAnglePoint.continuous).pow 2)
  have hnon : ∀ θ, 0 ≤ g θ := fun θ =>
    mul_nonneg (semicircleAngleWeight_nonneg θ) (sq_nonneg _)
  have hint : (∫ θ in (0 : ℝ)..Real.pi, g θ) = 0 := by
    simpa only [semicircleIntervalIntegral_angular, ContinuousMap.mul_apply, g, pow_two] using h
  have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae
    Real.pi_pos.le (Filter.Eventually.of_forall hnon) (hg.intervalIntegrable _ _)).mp hint
  rw [restrict_Ioc_eq_restrict_Icc] at hae
  have hz := Measure.eqOn_Icc_of_ae_eq volume (ne_of_lt Real.pi_pos) hae hg.continuousOn
    continuous_const.continuousOn
  have hi : Set.Ioo 0 Real.pi ⊆ {θ | f (semicircleAnglePoint θ) = 0} := by
    intro θ hθ
    have hw : 0 < semicircleAngleWeight θ := by
      unfold semicircleAngleWeight
      exact mul_pos (div_pos (by norm_num) Real.pi_pos)
        (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2))
    have hzθ : semicircleAngleWeight θ * (f (semicircleAnglePoint θ)) ^ 2 = 0 :=
      hz ⟨hθ.1.le, hθ.2.le⟩
    exact eq_zero_of_pow_eq_zero (mul_eq_zero.mp hzθ |>.resolve_left hw.ne')
  have hc : Set.Icc 0 Real.pi ⊆ {θ | f (semicircleAnglePoint θ) = 0} := by
    rw [← closure_Ioo (ne_of_lt Real.pi_pos)]
    exact closure_minimal hi (isClosed_eq
      (f.continuous.comp semicircleAnglePoint.continuous) continuous_const)
  apply ContinuousMap.ext
  intro x
  have hx : semicircleAnglePoint (Real.arccos (x.1 / 2)) = x := by
    apply Subtype.ext
    change 2 * Real.cos (Real.arccos (x.1 / 2)) = x.1
    rw [Real.cos_arccos (by linarith [x.2.1]) (by linarith [x.2.2])]
    ring
  have hx0 := hc ⟨Real.arccos_nonneg (x.1 / 2), Real.arccos_le_pi (x.1 / 2)⟩
  change f (semicircleAnglePoint (Real.arccos (x.1 / 2))) = 0 at hx0
  simpa only [hx, ContinuousMap.zero_apply] using hx0

theorem semicircularCalculus_eq_zero_iff (G : Type*) [One G] (f : C(SemicircleInterval, ℝ)) :
    semicircularCalculus G f = 0 ↔ f = 0 := by
  constructor
  · intro hf
    apply semicircleIntervalIntegral_square_faithful
    have h := semicircularCalculus_vacuum G (f * f)
    rw [map_mul, hf, zero_mul] at h
    have hz : vacuumFunctional (0 : ListHilbert G →L[ℂ] ListHilbert G) = 0 :=
      (vacuumFunctionalCLM G).map_zero
    rw [hz] at h
    exact_mod_cast h.symm
  · rintro rfl
    exact map_zero _

theorem semicircularCalculus_injective (G : Type*) [One G] :
    Function.Injective (semicircularCalculus G) := by
  intro f g h
  apply sub_eq_zero.mp
  apply (semicircularCalculus_eq_zero_iff G (f - g)).mp
  rw [map_sub, h, sub_self]

attribute [local instance] listHilbert_nontrivial listOperator_isometricCFC

theorem semicircularCalculus_eq_zero_of_vanishes (G : Type*) [One G]
    (f : C(SemicircleInterval, ℝ))
    (hf : ∀ (x : spectrum ℝ (semicircularOperator G)),
      f ⟨x.1, semicircular_real_spectrum_subset G x.2⟩ = 0) :
    semicircularCalculus G f = 0 := by
  unfold semicircularCalculus cfcHomSuperset
  rw [StarAlgHom.comp_apply]
  convert map_zero (cfcHom (R := ℝ) (show IsSelfAdjoint (semicircularOperator G) from
    semicircularOperator_selfadjoint G)) using 1
  congr 1
  ext x
  exact hf x

theorem semicircular_real_spectrum_eq (G : Type*) [One G] :
    spectrum ℝ (semicircularOperator G) = Set.Icc (-2 : ℝ) 2 := by
  apply Set.Subset.antisymm (semicircular_real_spectrum_subset G)
  let f : C(SemicircleInterval, ℝ) :=
    ⟨fun x => Metric.infDist x.1 (spectrum ℝ (semicircularOperator G)),
      (Metric.continuous_infDist_pt _).comp continuous_subtype_val⟩
  have hf : semicircularCalculus G f = 0 := by
    apply semicircularCalculus_eq_zero_of_vanishes
    intro x
    exact Metric.infDist_zero_of_mem x.2
  have hf0 := (semicircularCalculus_eq_zero_iff G f).mp hf
  have hclosed : IsClosed (spectrum ℝ (semicircularOperator G)) :=
    spectrum.isClosed (semicircularOperator G)
  have hnonempty : (spectrum ℝ (semicircularOperator G)).Nonempty :=
    ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) (semicircularOperator G)
      (show IsSelfAdjoint (semicircularOperator G) from semicircularOperator_selfadjoint G)
  intro x hx
  have hd : Metric.infDist x (spectrum ℝ (semicircularOperator G)) = 0 :=
    congrArg (fun k : C(SemicircleInterval, ℝ) => k ⟨x, hx⟩) hf0
  exact (hclosed.mem_iff_infDist_zero hnonempty).mpr hd

theorem semicircularCalculus_norm (G : Type*) [One G] (f : C(SemicircleInterval, ℝ)) :
    ‖semicircularCalculus G f‖ = ‖f‖ := by
  let r : C(spectrum ℝ (semicircularOperator G), ℝ) :=
    f.comp ⟨fun x => ⟨x.1, semicircular_real_spectrum_subset G x.2⟩,
      continuous_subtype_val.subtype_mk _⟩
  have he : semicircularCalculus G f = cfcHom (R := ℝ)
      (show IsSelfAdjoint (semicircularOperator G) from semicircularOperator_selfadjoint G) r := rfl
  have hn : ‖cfcHom (R := ℝ)
      (show IsSelfAdjoint (semicircularOperator G) from semicircularOperator_selfadjoint G) r‖ =
      ‖r‖ := norm_cfcHom (semicircularOperator G) r
        (show IsSelfAdjoint (semicircularOperator G) from semicircularOperator_selfadjoint G)
  rw [he, hn]
  apply le_antisymm
  · apply (r.norm_le (norm_nonneg f)).mpr
    intro x
    exact f.norm_coe_le_norm ⟨x.1, semicircular_real_spectrum_subset G x.2⟩
  · apply (f.norm_le (norm_nonneg r)).mpr
    intro x
    have hx : x.1 ∈ spectrum ℝ (semicircularOperator G) := by
      rw [semicircular_real_spectrum_eq]
      exact x.2
    exact r.norm_coe_le_norm ⟨x.1, hx⟩

theorem semicircularCalculus_isometry (G : Type*) [One G] :
    Isometry (semicircularCalculus G) :=
  AddMonoidHomClass.isometry_of_norm (semicircularCalculus G) (semicircularCalculus_norm G)

theorem semicircularOperator_norm_eq_two (G : Type*) [One G] :
    ‖semicircularOperator G‖ = 2 := by
  apply le_antisymm (semicircularOperator_norm_le G)
  have h : (2 : ℝ) ∈ spectrum ℝ (semicircularOperator G) := by
    rw [semicircular_real_spectrum_eq]
    constructor <;> norm_num
  simpa using spectrum.norm_le_norm_of_mem h

end CStarAbsorption
