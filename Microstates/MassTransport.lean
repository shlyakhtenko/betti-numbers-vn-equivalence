import Microstates.CutAction
import Microstates.RangeTrace

/-!
# The integrated rectangular trace

For a field of rectangular operators equivariant under simultaneous translation
of both group indices, the two Gram operators have equal integrated traces.
Tonelli's theorem allows either side to be infinite.
-/

namespace Microstates.MassTransport

open Complementation MeasureTheory ContinuousLinearMap Rectangular MatrixTrace
open scoped ENNReal

variable {G Ω : Type*} [Group G] [MeasurableSpace Ω]

/-- Transport the mass at (k,1) to (1,k⁻¹) using the action of k⁻¹.
Only the measure preserving action is needed here. -/
theorem transport [Countable G] (a : CutAction.Data G Ω) (m : Ω → G → G → ℝ≥0∞)
    (hm : ∀ k h, Measurable (fun ω ↦ m ω k h))
    (hc : ∀ g ω k h, m (a.act g ω) k h = m ω (k * g) (h * g)) :
    (∫⁻ ω, ∑' k, m ω k 1 ∂a.μ) = ∫⁻ ω, ∑' h, m ω 1 h ∂a.μ := by
  rw [lintegral_tsum (fun k ↦ (hm k 1).aemeasurable),
    lintegral_tsum (fun h ↦ (hm 1 h).aemeasurable),
    ← (Equiv.inv G).tsum_eq (fun h ↦ ∫⁻ ω, m ω 1 h ∂a.μ)]
  apply tsum_congr
  intro k
  rw [← (a.preserves k⁻¹).lintegral_comp (hm k 1)]
  simp only [hc, mul_inv_cancel, one_mul, Equiv.inv_apply]

variable {F I : Type*} [Fintype F] [Fintype I]
local notation "HF" => PiLp 2 (fun _ : F ↦ GroupHilbert G)
local notation "HI" => PiLp 2 (fun _ : I ↦ GroupHilbert G)

/-- The squared Hilbert–Schmidt norm of the finite matrix at group positions k,h. -/
noncomputable def mass (D : HF →L[ℂ] HI) (k h : G) : ℝ :=
  ∑ i : F, ∑ j : I, ‖entry D j i (groupDelta h) k‖ ^ 2

omit [Group G] in
theorem mass_nonneg (D : HF →L[ℂ] HI) (k h : G) : 0 ≤ mass D k h :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

omit [Group G] in
theorem entry_adjoint_coeff (D : HF →L[ℂ] HI) (i : F) (j : I) (k h : G) :
    entry (adjoint D) i j (groupDelta h) k = star (entry D j i (groupDelta k) h) := by
  rw [entry_adjoint, ← groupDelta_inner, star_eq_adjoint, adjoint_inner_right,
    ← inner_conj_symm (𝕜 := ℂ) (entry D j i (groupDelta k)) (groupDelta h), groupDelta_inner]
  rfl

omit [Group G] in
theorem mass_adjoint (D : HF →L[ℂ] HI) (k h : G) :
    mass (adjoint D) k h = mass D h k := by
  simp only [mass, entry_adjoint_coeff, norm_star]
  exact Finset.sum_comm

/-- Parseval at the identity column of the rectangular operator. -/
theorem hasSum_mass (D : HF →L[ℂ] HI) :
    HasSum (fun k ↦ mass D k 1) (tr ((adjoint D).comp D)) := by
  simp only [trace_comp, entry_adjoint, groupVectorFunctional_square_re, mass]
  exact hasSum_sum fun _ _ ↦ hasSum_sum fun _ _ ↦ Regular.square_sum _

theorem trace_in (D : HF →L[ℂ] HI) :
    ENNReal.ofReal (tr ((adjoint D).comp D)) = ∑' k, ENNReal.ofReal (mass D k 1) := by
  rw [← (hasSum_mass D).tsum_eq]
  exact ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mass_nonneg D k 1) (hasSum_mass D).summable

theorem trace_out (D : HF →L[ℂ] HI) :
    ENNReal.ofReal (tr (D.comp (adjoint D))) = ∑' h, ENNReal.ofReal (mass D 1 h) := by
  simpa only [adjoint_adjoint, mass_adjoint] using trace_in (adjoint D)

omit [Group G] in
theorem measurable_mass (A : Ω → HF →L[ℂ] HI)
    (hm : ∀ j i k h, Measurable (fun ω ↦ entry (A ω) j i (groupDelta h) k))
    (k h : G) : Measurable (fun ω ↦ mass (A ω) k h) :=
  Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    (hm j i k h).norm.pow_const 2

/-- Equality of integrated traces requires neither integrability nor a uniform
bound on the operators. Covariance is stated for the scalar matrix coefficients. -/
theorem lintegral_trace_eq [Countable G] (a : CutAction.Data G Ω) (A : Ω → HF →L[ℂ] HI)
    (hm : ∀ j i k h, Measurable (fun ω ↦ entry (A ω) j i (groupDelta h) k))
    (hc : ∀ g ω j i k h, entry (A (a.act g ω)) j i (groupDelta h) k =
      entry (A ω) j i (groupDelta (h * g)) (k * g)) :
    (∫⁻ ω, ENNReal.ofReal (tr ((adjoint (A ω)).comp (A ω))) ∂a.μ) =
      ∫⁻ ω, ENNReal.ofReal (tr ((A ω).comp (adjoint (A ω)))) ∂a.μ := by
  simp only [trace_in, trace_out]
  exact transport a (fun ω k h ↦ ENNReal.ofReal (mass (A ω) k h))
    (fun k h ↦ (measurable_mass A hm k h).ennreal_ofReal)
    (fun g ω k h ↦ by simp only [mass, hc])

end Microstates.MassTransport
