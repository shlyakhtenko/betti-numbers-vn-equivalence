import CStarAbsorption.SemicircleEndpointCutoff
import CStarAbsorption.SemicircularVacuumNorm
import CStarAbsorption.ConcreteFactors

/-! Bounded semicircular cutoff operators and convergence on the vacuum vector. -/
namespace CStarAbsorption
open MeasureTheory Filter
open scoped Topology

noncomputable def semicircleCutoffFunction (n : ℕ) : C(ℝ, ℂ) :=
  ⟨fun x => (semicircleCircleCutoff n (semicircleHaarCoordinate x) : ℂ),
    Complex.continuous_ofReal.comp ((semicircleCircleCutoff_continuous n).comp
      semicircleHaarCoordinate_continuous)⟩

noncomputable def semicircularCutoffOperator (G : Type*) [One G] (n : ℕ) :
    ListHilbert G →L[ℂ] ListHilbert G :=
  semicircularGlobalCalculus G (semicircleCutoffFunction n)

theorem semicircularCutoffOperator_norm_le (G : Type*) [One G] (n : ℕ) :
    ‖semicircularCutoffOperator G n‖ ≤ 2 := by
  apply semicircularGlobalCalculus_norm_le G _ 2 (by norm_num)
  intro x _
  change ‖(semicircleCircleCutoff n (semicircleHaarCoordinate x) : ℂ)‖ ≤ 2
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact semicircleCircleCutoff_abs_le n _

theorem semicircularCutoffOperator_mem_extension (G : Type*) [Group G] (n : ℕ) :
    semicircularCutoffOperator G n ∈ extensionAlgebra G :=
  semicircularComplexCalculus_mem_extension G _

theorem semicircularCutoffOperator_vacuum_sq_error (G : Type*) [Group G] (n : ℕ) :
    ‖(semicircularCutoffOperator G n - semicircularOperator G) (vacuum G)‖ ^ 2 =
      ∫ x, (semicircleCircleCutoff n (semicircleHaarCoordinate x) - x) ^ 2
        ∂semicircleMeasure := by
  have h : semicircularGlobalCalculus G (semicircleCutoffFunction n -
      semicircleGlobalCoordinate) = semicircularCutoffOperator G n - semicircularOperator G := by
    rw [semicircularGlobalCalculus_sub, semicircularGlobalCalculus_coordinate]
    rfl
  rw [← h, semicircularGlobalCalculus_vacuum_norm_sq]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    change ‖(semicircleCircleCutoff n (semicircleHaarCoordinate x) : ℂ) - (x : ℂ)‖ ^ 2 = _
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs])

theorem semicircularCutoffOperator_vacuum_sq_error_tendsto (G : Type*) [Group G] :
    Tendsto (fun n : ℕ =>
      ‖(semicircularCutoffOperator G n - semicircularOperator G) (vacuum G)‖ ^ 2)
      atTop (𝓝 0) := by
  simp_rw [semicircularCutoffOperator_vacuum_sq_error]
  exact semicircleCircleCutoff_integral_sq_error_tendsto

theorem semicircularCutoffOperator_vacuum_norm_error_tendsto (G : Type*) [Group G] :
    Tendsto (fun n : ℕ =>
      ‖(semicircularCutoffOperator G n - semicircularOperator G) (vacuum G)‖)
      atTop (𝓝 0) := by
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp
    (semicircularCutoffOperator_vacuum_sq_error_tendsto G)
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using h

theorem semicircularCutoffOperator_vacuum_error_tendsto (G : Type*) [Group G] :
    Tendsto (fun n : ℕ =>
      (semicircularCutoffOperator G n - semicircularOperator G) (vacuum G))
      atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (semicircularCutoffOperator_vacuum_norm_error_tendsto G)

end CStarAbsorption
